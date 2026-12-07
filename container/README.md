# Reproduce the container audit

Run these commands from a checkout of the published source. Install Docker Engine with Compose v2 on Ubuntu, or use Docker Desktop in Linux-container mode on Windows. The first build downloads the Ubuntu base image, Elan, the pinned Lean toolchain and project dependencies. The Docker build context includes the proof sources, configuration, and scripts. A Docker volume holds the Linux Lake cache between runs.

## Choose the Lean thread count

The same Dockerfile and Compose service run on Ubuntu and on Windows with Docker Desktop in Linux-container mode. Both read `LEAN_NUM_THREADS` from the launching shell. The examples use **24** on the maintainer’s Ubuntu server and **8** on the Windows workstation. Adjust either value for your CPU cores and concurrent workloads. On Windows, use the processors available to Docker’s Linux VM as your reference. On either platform, `docker info --format "{{.NCPU}}"` shows how many logical CPUs the Docker engine sees. Compose uses 24 if you leave the variable unset.

## Ubuntu

From the repository root, in Bash:

```bash
export LEAN_NUM_THREADS=24
docker compose -f compose.yaml -f container/compose.apparmor.yaml up --build -d audit
docker compose logs -f audit
```

## Windows Docker Desktop

From the repository root, in CMD:

```cmd
set "LEAN_NUM_THREADS=8"
docker compose up --build -d audit
docker compose logs -f audit
```

If the Linux engine on Windows lists AppArmor in `docker info --format "{{json .SecurityOptions}}"`, use the same two `-f` options as on Ubuntu when starting the service.

## What runs

The container runs the combined audit driver with `--three-kernels`. It builds 261 proof modules and both essay modules, runs the foundation checkpoints and declaration audits, checks the four theorem types and axiom dependencies, and invokes sandboxed Comparator once. The driver derives the runtime checker configuration from the repository's four-target configuration and the toolchain installed inside the container. See the [configuration from the successful Ubuntu run](../verification/ubuntu/comparator.json).

The container runs as UID 12001 with all Docker capabilities dropped. The Compose options relax Docker's outer seccomp and system-path restrictions, and the Ubuntu override relaxes its AppArmor profile, so bubblewrap can create its own user namespace and mount procfs. Use the configuration for this trusted checkout. Docker Desktop and Linux host policy must support nested user namespaces.

## Collect the run

The driver prints the exact path to its dated `result.json`. Closing the log viewer with Ctrl+C leaves the detached job running. After it finishes, check the exit status and copy the audit records **before removing or recreating the container**. From either shell:

```sh
docker compose ps -a audit
docker compose cp audit:/work/audit_full/. ./audit_full/
```

Create `audit_full` first if needed (`mkdir -p audit_full` in Bash, or `if not exist audit_full mkdir audit_full` in CMD). A completed run records `status` as `passed`, `sandbox` as `true`, a zero Comparator exit code, and acceptance by all three kernels. Each run produces its own result. The [published record](../verification/ubuntu/result.json) comes from the maintainer's original Ubuntu run.
