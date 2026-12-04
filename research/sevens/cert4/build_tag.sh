#!/bin/bash
# build all modules of a tag in dependency order with measurement
tag=$1; d=/home/user/algebra/lean/Proofs/Cert4
./measure.sh Cert4.P2_$tag
for f in $(ls $d | grep "^P3_${tag}_c" | sort -V); do ./measure.sh Cert4.${f%.lean}; done
./measure.sh Cert4.P3_$tag
./measure.sh Cert4.Top_$tag
