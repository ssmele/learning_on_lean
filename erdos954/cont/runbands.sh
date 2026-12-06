for spec in none 0.5:1 0.25:0.5 0.0625:0.25 0.001:0.0625; do
  python3 cont.py 14 20 8 ../t36.bin b_$spec $spec > log_$spec.txt
done
