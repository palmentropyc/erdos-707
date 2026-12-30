#!/bin/sh
set -eu

mkdir -p logs

echo "Running verify_all.py..."
PYTHONDONTWRITEBYTECODE=1 python3 verify_all.py > logs/verify_all.log
cat logs/verify_all.log

echo ""
echo "Running verify_independent.py..."
PYTHONDONTWRITEBYTECODE=1 python3 verify_independent.py > logs/verify_independent.log
cat logs/verify_independent.log

echo ""
echo "ALL CHECKS PASSED."
