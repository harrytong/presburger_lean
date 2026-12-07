FROM ubuntu:26.04
RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    bash ca-certificates curl git python3 bubblewrap zstd tar unzip build-essential libgmp-dev libatomic1 \
    && rm -rf /var/lib/apt/lists/*
RUN useradd --create-home --uid 12001 --user-group --shell /bin/bash auditor \
    && install -d -o auditor -g auditor /work /work/.lake
ENV HOME=/home/auditor
ENV PATH=/home/auditor/.elan/bin:$PATH
ENV ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
USER auditor
WORKDIR /home/auditor
RUN curl -fsSL https://elan.lean-lang.org/elan-init.sh -o /tmp/elan-init.sh \
    && sh /tmp/elan-init.sh -y --default-toolchain none --no-modify-path \
    && elan toolchain install "$ELAN_TOOLCHAIN" && lean --version && lake --version
WORKDIR /work
COPY --chown=auditor:auditor . /work/
CMD ["python3", "-u", "audit_presburger.py", "--three-kernels"]
