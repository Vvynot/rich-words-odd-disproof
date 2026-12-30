# Reproducibility Guide

## 1. Clean-Room Lean 4 Verification (~3 min on 2 CPU cores)
```bash
git clone https://github.com/VyMath/rich-words-odd-disproof.git
cd rich-words-odd-disproof/lean
lake exe cache get
lake build MathProof.RichWordsOddDisproof
lake env lean --stdin << 'LEAN'
import MathProof.RichWordsOddDisproof
#check @RichWordsOddDisproof.rich_words_odd_disproof
#print axioms RichWordsOddDisproof.rich_words_odd_disproof
#print axioms RichWordsOddDisproof.w_odd_attainsExp
#print axioms RichWordsOddDisproof.w_odd_surj
LEAN
```

## 2. Independent Python & C++ Verification
```bash
cd ../scripts
python3 verify.py
g++ -std=c++17 -Wall -Wextra -O2 verify_infinite_odd_disproof.cpp -o verify_infinite_odd_disproof
./verify_infinite_odd_disproof
```

## 3. Checksum Verification
```bash
cd ..
sha256sum -c SHA256SUMS
```
