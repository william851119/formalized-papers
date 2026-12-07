import ConvexHoles.RunBrackets

namespace ConvexHoles.DoubleRun
open scoped Classical
noncomputable section

abbrev Witness := ℕ×ℕ×ℕ×ℕ
def witness (t : ℕ→ℕ→ℕ→Bool) (z : Witness) : Bool := triangle t z.1 z.2.1 z.2.2.1 z.2.2.2

def upperWitnesses : List Witness := [
  (0,1,4,5), (0,1,5,6), (0,1,4,6), (0,4,5,6), (2,1,4,5),
  (2,1,5,6), (2,1,4,6), (2,4,5,6), (3,1,4,5), (3,1,5,6),
  (3,1,4,6), (3,4,5,6), (1,4,5,6), (1,4,5,7), (1,5,6,7),
  (1,4,6,7), (5,1,4,6), (5,1,4,7), (5,1,6,7), (5,4,6,7),
  (4,1,5,6), (4,1,5,7), (4,1,6,7), (4,5,6,7), (6,1,4,5),
  (6,1,5,7), (6,1,4,7), (6,4,5,7), (7,1,4,5), (7,1,5,6),
  (7,1,4,6), (7,4,5,6)]

def lowerWitnesses : List Witness := [
  (0,2,4,6), (0,3,4,6), (0,2,3,6), (0,2,3,4), (1,2,4,6),
  (1,3,4,6), (1,2,3,6), (1,2,3,4), (5,2,4,6), (5,3,4,6),
  (5,2,3,6), (5,2,3,4), (6,2,3,4), (6,2,4,7), (6,3,4,7),
  (6,2,3,7), (4,2,3,6), (4,2,6,7), (4,3,6,7), (4,2,3,7),
  (2,3,4,6), (2,4,6,7), (2,3,6,7), (2,3,4,7), (3,2,4,6),
  (3,4,6,7), (3,2,6,7), (3,2,4,7), (7,2,4,6), (7,3,4,6),
  (7,2,3,6), (7,2,3,4)]

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

/-- The determinant implication for Claim 12.3. The two witness lists
record exactly the possible triangular obstructions to extending its
two marked quadrilaterals by the next point. -/
theorem first_conflict (F : Frame 8)
    (s10221 : sortedTurn F.turn 8 0 4=true)
    (s10222 : sortedTurn F.turn 8 0 5=true)
    (s10223 : sortedTurn F.turn 8 0 6=true)
    (s10224 : sortedTurn F.turn 8 0 7=true)
    (s10225 : sortedTurn F.turn 8 1 4=true)
    (s10226 : sortedTurn F.turn 8 1 5=true)
    (s10227 : sortedTurn F.turn 8 1 6=true)
    (s10228 : sortedTurn F.turn 8 1 7=true)
    (s10229 : sortedTurn F.turn 8 2 4=true)
    (s10230 : sortedTurn F.turn 8 2 5=true)
    (s10231 : sortedTurn F.turn 8 2 6=true)
    (s10232 : sortedTurn F.turn 8 2 7=true)
    (s10233 : sortedTurn F.turn 8 3 4=true)
    (s10234 : sortedTurn F.turn 8 3 5=true)
    (s10235 : sortedTurn F.turn 8 3 6=true)
    (s10236 : sortedTurn F.turn 8 3 7=true)
    (s10237 : sortedTurn F.turn 8 0 2=true)
    (s10238 : sortedTurn F.turn 8 0 3=true)
    (s10239 : sortedTurn F.turn 8 5 4=true)
    (s10240 : sortedTurn F.turn 0 2 1=true)
    (s10241 : sortedTurn F.turn 0 3 2=true)
    (s10242 : sortedTurn F.turn 0 2 4=true)
    (s10243 : sortedTurn F.turn 0 4 1=true)
    (s10244 : sortedTurn F.turn 0 2 5=true)
    (s10245 : sortedTurn F.turn 0 5 1=true)
    (s10246 : sortedTurn F.turn 0 3 6=true)
    (s10247 : sortedTurn F.turn 0 6 2=true)
    (s10248 : sortedTurn F.turn 0 7 3=true)
    (s10249 : sortedTurn F.turn 2 3 4=true)
    (s10250 : sortedTurn F.turn 2 3 5=true)
    (s10251 : sortedTurn F.turn 2 3 6=true)
    (s10252 : sortedTurn F.turn 2 3 7=true)
    (s10253 : sortedTurn F.turn 2 4 5=true)
    (s10254 : sortedTurn F.turn 4 1 5=true)
    (s10255 : sortedTurn F.turn 5 4 6=true)
    (o10448 : (upperWitnesses.any (witness F.turn))=true)
    (o10641 : (lowerWitnesses.any (witness F.turn))=true)
    : False := by
  let a1 := F.turn 0 1 2
  let a3 := F.turn 0 1 4
  let a4 := F.turn 0 1 5
  let a5 := F.turn 0 1 6
  let a6 := F.turn 0 1 7
  let a8 := F.turn 0 2 3
  let a9 := F.turn 0 2 4
  let a10 := F.turn 0 2 5
  let a11 := F.turn 0 2 6
  let a12 := F.turn 0 2 7
  let a13 := F.turn 0 2 8
  let a14 := F.turn 0 3 4
  let a15 := F.turn 0 3 5
  let a16 := F.turn 0 3 6
  let a17 := F.turn 0 3 7
  let a18 := F.turn 0 3 8
  let a19 := F.turn 0 4 5
  let a20 := F.turn 0 4 6
  let a21 := F.turn 0 4 7
  let a22 := F.turn 0 4 8
  let a23 := F.turn 0 5 6
  let a25 := F.turn 0 5 8
  let a26 := F.turn 0 6 7
  let a27 := F.turn 0 6 8
  let a28 := F.turn 0 7 8
  let a29 := F.turn 1 2 3
  let a30 := F.turn 1 2 4
  let a31 := F.turn 1 2 5
  let a32 := F.turn 1 2 6
  let a33 := F.turn 1 2 7
  let a35 := F.turn 1 3 4
  let a36 := F.turn 1 3 5
  let a37 := F.turn 1 3 6
  let a40 := F.turn 1 4 5
  let a41 := F.turn 1 4 6
  let a42 := F.turn 1 4 7
  let a43 := F.turn 1 4 8
  let a44 := F.turn 1 5 6
  let a45 := F.turn 1 5 7
  let a46 := F.turn 1 5 8
  let a47 := F.turn 1 6 7
  let a49 := F.turn 1 7 8
  let a50 := F.turn 2 3 4
  let a51 := F.turn 2 3 5
  let a52 := F.turn 2 3 6
  let a53 := F.turn 2 3 7
  let a55 := F.turn 2 4 5
  let a56 := F.turn 2 4 6
  let a57 := F.turn 2 4 7
  let a58 := F.turn 2 4 8
  let a59 := F.turn 2 5 6
  let a61 := F.turn 2 5 8
  let a62 := F.turn 2 6 7
  let a63 := F.turn 2 6 8
  let a64 := F.turn 2 7 8
  let a65 := F.turn 3 4 5
  let a66 := F.turn 3 4 6
  let a67 := F.turn 3 4 7
  let a68 := F.turn 3 4 8
  let a69 := F.turn 3 5 6
  let a71 := F.turn 3 5 8
  let a72 := F.turn 3 6 7
  let a73 := F.turn 3 6 8
  let a74 := F.turn 3 7 8
  let a75 := F.turn 4 5 6
  let a76 := F.turn 4 5 7
  let a77 := F.turn 4 5 8
  let a78 := F.turn 4 6 7
  let a81 := F.turn 5 6 7
  let a85 := triangle F.turn 0 1 4 5
  let a86 := triangle F.turn 0 1 5 6
  let a87 := triangle F.turn 0 1 4 6
  let a88 := triangle F.turn 0 4 5 6
  let a89 := triangle F.turn 2 1 4 5
  let a90 := triangle F.turn 2 1 5 6
  let a91 := triangle F.turn 2 1 4 6
  let a92 := triangle F.turn 2 4 5 6
  let a93 := triangle F.turn 3 1 4 5
  let a94 := triangle F.turn 3 1 5 6
  let a95 := triangle F.turn 3 1 4 6
  let a96 := triangle F.turn 3 4 5 6
  let a97 := triangle F.turn 1 4 5 6
  let a98 := triangle F.turn 1 4 5 7
  let a99 := triangle F.turn 1 5 6 7
  let a100 := triangle F.turn 1 4 6 7
  let a101 := triangle F.turn 5 1 4 6
  let a102 := triangle F.turn 5 1 4 7
  let a103 := triangle F.turn 5 1 6 7
  let a104 := triangle F.turn 5 4 6 7
  let a105 := triangle F.turn 4 1 5 6
  let a106 := triangle F.turn 4 1 5 7
  let a107 := triangle F.turn 4 1 6 7
  let a108 := triangle F.turn 4 5 6 7
  let a109 := triangle F.turn 6 1 4 5
  let a110 := triangle F.turn 6 1 5 7
  let a111 := triangle F.turn 6 1 4 7
  let a112 := triangle F.turn 6 4 5 7
  let a113 := triangle F.turn 7 1 4 5
  let a114 := triangle F.turn 7 1 5 6
  let a115 := triangle F.turn 7 1 4 6
  let a116 := triangle F.turn 7 4 5 6
  let a117 := triangle F.turn 0 2 4 6
  let a118 := triangle F.turn 0 3 4 6
  let a119 := triangle F.turn 0 2 3 6
  let a120 := triangle F.turn 0 2 3 4
  let a121 := triangle F.turn 1 2 4 6
  let a122 := triangle F.turn 1 3 4 6
  let a123 := triangle F.turn 1 2 3 6
  let a124 := triangle F.turn 1 2 3 4
  let a125 := triangle F.turn 5 2 4 6
  let a126 := triangle F.turn 5 3 4 6
  let a127 := triangle F.turn 5 2 3 6
  let a128 := triangle F.turn 5 2 3 4
  let a129 := triangle F.turn 6 2 3 4
  let a130 := triangle F.turn 6 2 4 7
  let a131 := triangle F.turn 6 3 4 7
  let a132 := triangle F.turn 6 2 3 7
  let a133 := triangle F.turn 4 2 3 6
  let a134 := triangle F.turn 4 2 6 7
  let a135 := triangle F.turn 4 3 6 7
  let a136 := triangle F.turn 4 2 3 7
  let a137 := triangle F.turn 2 3 4 6
  let a138 := triangle F.turn 2 4 6 7
  let a139 := triangle F.turn 2 3 6 7
  let a140 := triangle F.turn 2 3 4 7
  let a141 := triangle F.turn 3 2 4 6
  let a142 := triangle F.turn 3 4 6 7
  let a143 := triangle F.turn 3 2 6 7
  let a144 := triangle F.turn 3 2 4 7
  let a145 := triangle F.turn 7 2 4 6
  let a146 := triangle F.turn 7 3 4 6
  let a147 := triangle F.turn 7 2 3 6
  let a148 := triangle F.turn 7 2 3 4
  have r619 (h0 : a8=false) (h1 : a22=true) (h2 : a9=true) (h3 : a18=true) (h4 : a13=true) (h5 : a14=false) : False := by
    have rule := F.rank 0 2 3 4 8 (by decide) (by decide)
    change ¬((a8 == a22) = (!(a9 == a18)) ∧ (!(a9 == a18)) = (a13 == a14)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r667 (h0 : a8=false) (h1 : a25=true) (h2 : a10=true) (h3 : a18=true) (h4 : a13=true) (h5 : a15=false) : False := by
    have rule := F.rank 0 2 3 5 8 (by decide) (by decide)
    change ¬((a8 == a25) = (!(a10 == a18)) ∧ (!(a10 == a18)) = (a13 == a15)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r715 (h0 : a8=false) (h1 : a28=true) (h2 : a12=true) (h3 : a18=true) (h4 : a13=true) (h5 : a17=false) : False := by
    have rule := F.rank 0 2 3 7 8 (by decide) (by decide)
    change ¬((a8 == a28) = (!(a12 == a18)) ∧ (!(a12 == a18)) = (a13 == a17)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r785 (h0 : a9=true) (h1 : a27=true) (h2 : a11=false) (h3 : a22=true) (h4 : a13=true) (h5 : a20=true) : False := by
    have rule := F.rank 0 2 4 6 8 (by decide) (by decide)
    change ¬((a9 == a27) = (!(a11 == a22)) ∧ (!(a11 == a22)) = (a13 == a20)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r833 (h0 : a10=true) (h1 : a27=true) (h2 : a11=false) (h3 : a25=true) (h4 : a13=true) (h5 : a23=true) : False := by
    have rule := F.rank 0 2 5 6 8 (by decide) (by decide)
    change ¬((a10 == a27) = (!(a11 == a25)) ∧ (!(a11 == a25)) = (a13 == a23)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r961 (h0 : a14=true) (h1 : a28=true) (h2 : a17=false) (h3 : a22=true) (h4 : a18=true) (h5 : a21=true) : False := by
    have rule := F.rank 0 3 4 7 8 (by decide) (by decide)
    change ¬((a14 == a28) = (!(a17 == a22)) ∧ (!(a17 == a22)) = (a18 == a21)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r1025 (h0 : a16=true) (h1 : a28=true) (h2 : a17=false) (h3 : a27=true) (h4 : a18=true) (h5 : a26=true) : False := by
    have rule := F.rank 0 3 6 7 8 (by decide) (by decide)
    change ¬((a16 == a28) = (!(a17 == a27)) ∧ (!(a17 == a27)) = (a18 == a26)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r1571 (h0 : a3=false) (h1 : a47=true) (h2 : a5=false) (h3 : a42=false) (h4 : a6=false) (h5 : a41=true) : False := by
    have rule := F.rank 1 0 4 6 7 (by decide) (by decide)
    change ¬(((!a3) == a47) = (!((!a5) == a42)) ∧ (!((!a5) == a42)) = ((!a6) == a41)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r1619 (h0 : a4=false) (h1 : a47=true) (h2 : a5=false) (h3 : a45=false) (h4 : a6=false) (h5 : a44=true) : False := by
    have rule := F.rank 1 0 5 6 7 (by decide) (by decide)
    change ¬(((!a4) == a47) = (!((!a5) == a45)) ∧ (!((!a5) == a45)) = ((!a6) == a44)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r2203 (h0 : a40=false) (h1 : a49=true) (h2 : a42=true) (h3 : a46=true) (h4 : a43=true) (h5 : a45=false) : False := by
    have rule := F.rank 1 4 5 7 8 (by decide) (by decide)
    change ¬((a40 == a49) = (!(a42 == a46)) ∧ (!(a42 == a46)) = (a43 == a45)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r2443 (h0 : a1=false) (h1 : a62=true) (h2 : a11=false) (h3 : a33=false) (h4 : a12=false) (h5 : a32=true) : False := by
    have rule := F.rank 2 0 1 6 7 (by decide) (by decide)
    change ¬((a1 == a62) = (!((!a11) == (!a33))) ∧ (!((!a11) == (!a33))) = ((!a12) == (!a32))) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r2716 (h0 : a9=true) (h1 : a63=true) (h2 : a11=false) (h3 : a58=true) (h4 : a13=true) (h5 : a56=true) : False := by
    have rule := F.rank 2 0 4 6 8 (by decide) (by decide)
    change ¬(((!a9) == a63) = (!((!a11) == a58)) ∧ (!((!a11) == a58)) = ((!a13) == a56)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r2732 (h0 : a9=true) (h1 : a64=true) (h2 : a12=false) (h3 : a58=true) (h4 : a13=true) (h5 : a57=true) : False := by
    have rule := F.rank 2 0 4 7 8 (by decide) (by decide)
    change ¬(((!a9) == a64) = (!((!a12) == a58)) ∧ (!((!a12) == a58)) = ((!a13) == a57)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r2764 (h0 : a10=true) (h1 : a63=true) (h2 : a11=false) (h3 : a61=true) (h4 : a13=true) (h5 : a59=true) : False := by
    have rule := F.rank 2 0 5 6 8 (by decide) (by decide)
    change ¬(((!a10) == a63) = (!((!a11) == a61)) ∧ (!((!a11) == a61)) = ((!a13) == a59)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r3852 (h0 : a14=true) (h1 : a74=true) (h2 : a17=false) (h3 : a68=true) (h4 : a18=true) (h5 : a67=true) : False := by
    have rule := F.rank 3 0 4 7 8 (by decide) (by decide)
    change ¬(((!a14) == a74) = (!((!a17) == a68)) ∧ (!((!a17) == a68)) = ((!a18) == a67)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r3916 (h0 : a16=true) (h1 : a74=true) (h2 : a17=false) (h3 : a73=true) (h4 : a18=true) (h5 : a72=true) : False := by
    have rule := F.rank 3 0 6 7 8 (by decide) (by decide)
    change ¬(((!a16) == a74) = (!((!a17) == a73)) ∧ (!((!a17) == a73)) = ((!a18) == a72)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r4560 (h0 : a3=false) (h1 : a58=true) (h2 : a9=true) (h3 : a43=true) (h4 : a22=true) (h5 : a30=false) : False := by
    have rule := F.rank 4 0 1 2 8 (by decide) (by decide)
    change ¬((a3 == (!a58)) = (!(a9 == (!a43))) ∧ (!(a9 == (!a43))) = ((!a22) == a30)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r4624 (h0 : a3=false) (h1 : a68=true) (h2 : a14=true) (h3 : a43=true) (h4 : a22=true) (h5 : a35=false) : False := by
    have rule := F.rank 4 0 1 3 8 (by decide) (by decide)
    change ¬((a3 == (!a68)) = (!(a14 == (!a43))) ∧ (!(a14 == (!a43))) = ((!a22) == a35)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r4683 (h0 : a3=false) (h1 : a78=true) (h2 : a20=false) (h3 : a42=false) (h4 : a21=false) (h5 : a41=true) : False := by
    have rule := F.rank 4 0 1 6 7 (by decide) (by decide)
    change ¬((a3 == a78) = (!((!a20) == (!a42))) ∧ (!((!a20) == (!a42))) = ((!a21) == (!a41))) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r4791 (h0 : a9=true) (h1 : a75=false) (h2 : a19=false) (h3 : a56=false) (h4 : a20=false) (h5 : a55=true) : False := by
    have rule := F.rank 4 0 2 5 6 (by decide) (by decide)
    change ¬((a9 == a75) = (!((!a19) == (!a56))) ∧ (!((!a19) == (!a56))) = ((!a20) == (!a55))) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r4987 (h0 : a19=true) (h1 : a78=true) (h2 : a20=false) (h3 : a76=true) (h4 : a21=false) (h5 : a75=false) : False := by
    have rule := F.rank 4 0 5 6 7 (by decide) (by decide)
    change ¬(((!a19) == a78) = (!((!a20) == a76)) ∧ (!((!a20) == a76)) = ((!a21) == a75)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r5111 (h0 : a30=true) (h1 : a75=false) (h2 : a40=false) (h3 : a56=false) (h4 : a41=false) (h5 : a55=true) : False := by
    have rule := F.rank 4 1 2 5 6 (by decide) (by decide)
    change ¬((a30 == a75) = (!((!a40) == (!a56))) ∧ (!((!a40) == (!a56))) = ((!a41) == (!a55))) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r5365 (h0 : a50=true) (h1 : a75=false) (h2 : a55=true) (h3 : a66=true) (h4 : a56=false) (h5 : a65=true) : False := by
    have rule := F.rank 4 2 3 5 6 (by decide) (by decide)
    change ¬((a50 == a75) = (!((!a55) == (!a66))) ∧ (!((!a55) == (!a66))) = ((!a56) == (!a65))) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r5398 (h0 : a50=true) (h1 : a77=false) (h2 : a55=true) (h3 : a68=true) (h4 : a58=true) (h5 : a65=false) : False := by
    have rule := F.rank 4 2 3 5 8 (by decide) (by decide)
    change ¬((a50 == a77) = (!((!a55) == (!a68))) ∧ (!((!a55) == (!a68))) = ((!a58) == (!a65))) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r5680 (h0 : a4=false) (h1 : a61=true) (h2 : a10=true) (h3 : a46=true) (h4 : a25=true) (h5 : a31=false) : False := by
    have rule := F.rank 5 0 1 2 8 (by decide) (by decide)
    change ¬((a4 == (!a61)) = (!(a10 == (!a46))) ∧ (!(a10 == (!a46))) = ((!a25) == a31)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r5744 (h0 : a4=false) (h1 : a71=true) (h2 : a15=true) (h3 : a46=true) (h4 : a25=true) (h5 : a36=false) : False := by
    have rule := F.rank 5 0 1 3 8 (by decide) (by decide)
    change ¬((a4 == (!a71)) = (!(a15 == (!a46))) ∧ (!(a15 == (!a46))) = ((!a25) == a36)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r6225 (h0 : a31=true) (h1 : a75=false) (h2 : a40=false) (h3 : a59=false) (h4 : a44=false) (h5 : a55=true) : False := by
    have rule := F.rank 5 1 2 4 6 (by decide) (by decide)
    change ¬((a31 == (!a75)) = (!(a40 == (!a59))) ∧ (!(a40 == (!a59))) = ((!a44) == a55)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r6781 (h0 : a5=false) (h1 : a62=true) (h2 : a11=false) (h3 : a47=false) (h4 : a26=false) (h5 : a32=true) : False := by
    have rule := F.rank 6 0 1 2 7 (by decide) (by decide)
    change ¬((a5 == (!a62)) = (!(a11 == (!a47))) ∧ (!(a11 == (!a47))) = ((!a26) == a32)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r6893 (h0 : a5=false) (h1 : a78=true) (h2 : a20=false) (h3 : a47=false) (h4 : a26=false) (h5 : a41=true) : False := by
    have rule := F.rank 6 0 1 4 7 (by decide) (by decide)
    change ¬((a5 == (!a78)) = (!(a20 == (!a47))) ∧ (!(a20 == (!a47))) = ((!a26) == a41)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r7024 (h0 : a11=false) (h1 : a73=true) (h2 : a16=true) (h3 : a63=true) (h4 : a27=true) (h5 : a52=false) : False := by
    have rule := F.rank 6 0 2 3 8 (by decide) (by decide)
    change ¬((a11 == (!a73)) = (!(a16 == (!a63))) ∧ (!(a16 == (!a63))) = ((!a27) == a52)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r7049 (h0 : a11=false) (h1 : a78=false) (h2 : a20=false) (h3 : a62=true) (h4 : a26=false) (h5 : a56=false) : False := by
    have rule := F.rank 6 0 2 4 7 (by decide) (by decide)
    change ¬((a11 == (!a78)) = (!(a20 == (!a62))) ∧ (!(a20 == (!a62))) = ((!a26) == a56)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r7081 (h0 : a11=false) (h1 : a81=false) (h2 : a23=false) (h3 : a62=true) (h4 : a26=false) (h5 : a59=false) : False := by
    have rule := F.rank 6 0 2 5 7 (by decide) (by decide)
    change ¬((a11 == (!a81)) = (!(a23 == (!a62))) ∧ (!(a23 == (!a62))) = ((!a26) == a59)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r7225 (h0 : a20=false) (h1 : a81=false) (h2 : a23=false) (h3 : a78=true) (h4 : a26=false) (h5 : a75=false) : False := by
    have rule := F.rank 6 0 4 5 7 (by decide) (by decide)
    change ¬((a20 == (!a81)) = (!(a23 == (!a78))) ∧ (!(a23 == (!a78))) = ((!a26) == a75)) at rule
    exact rule (by simp [h0, h1, h2, h3, h4, h5])
  have r10090 (h0 : a33=true) (h1 : a12=false) (h2 : a6=true) (h3 : a1=false) : False := by
    have rule := F.affine 0 1 2 7 (by decide) (by decide) (by decide) (by decide)
    change ¬(a33 = (!a12) ∧ (!a12) = a6 ∧ a6 = (!a1)) at rule
    exact rule (by simp [h0, h1, h2, h3])
  have r10102 (h0 : a41=true) (h1 : a20=false) (h2 : a5=true) (h3 : a3=false) : False := by
    have rule := F.affine 0 1 4 6 (by decide) (by decide) (by decide) (by decide)
    change ¬(a41 = (!a20) ∧ (!a20) = a5 ∧ a5 = (!a3)) at rule
    exact rule (by simp [h0, h1, h2, h3])
  have r10161 (h0 : a56=false) (h1 : a41=true) (h2 : a32=false) (h3 : a30=true) : False := by
    have rule := F.affine 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
    change ¬(a56 = (!a41) ∧ (!a41) = a32 ∧ a32 = (!a30)) at rule
    exact rule (by simp [h0, h1, h2, h3])
  have r10221 (h0 : a22=false) : False := by
    change a22=true at s10221
    simp [h0] at s10221
  have r10222 (h0 : a25=false) : False := by
    change a25=true at s10222
    simp [h0] at s10222
  have r10223 (h0 : a27=false) : False := by
    change a27=true at s10223
    simp [h0] at s10223
  have r10224 (h0 : a28=false) : False := by
    change a28=true at s10224
    simp [h0] at s10224
  have r10225 (h0 : a43=false) : False := by
    change a43=true at s10225
    simp [h0] at s10225
  have r10226 (h0 : a46=false) : False := by
    change a46=true at s10226
    simp [h0] at s10226
  have r10228 (h0 : a49=false) : False := by
    change a49=true at s10228
    simp [h0] at s10228
  have r10229 (h0 : a58=false) : False := by
    change a58=true at s10229
    simp [h0] at s10229
  have r10230 (h0 : a61=false) : False := by
    change a61=true at s10230
    simp [h0] at s10230
  have r10231 (h0 : a63=false) : False := by
    change a63=true at s10231
    simp [h0] at s10231
  have r10232 (h0 : a64=false) : False := by
    change a64=true at s10232
    simp [h0] at s10232
  have r10233 (h0 : a68=false) : False := by
    change a68=true at s10233
    simp [h0] at s10233
  have r10234 (h0 : a71=false) : False := by
    change a71=true at s10234
    simp [h0] at s10234
  have r10235 (h0 : a73=false) : False := by
    change a73=true at s10235
    simp [h0] at s10235
  have r10236 (h0 : a74=false) : False := by
    change a74=true at s10236
    simp [h0] at s10236
  have r10237 (h0 : a13=false) : False := by
    change a13=true at s10237
    simp [h0] at s10237
  have r10238 (h0 : a18=false) : False := by
    change a18=true at s10238
    simp [h0] at s10238
  have r10239 (h0 : a77=true) : False := by
    change (!a77)=true at s10239
    simp [h0] at s10239
  have r10240 (h0 : a1=true) : False := by
    change (!a1)=true at s10240
    simp [h0] at s10240
  have r10241 (h0 : a8=true) : False := by
    change (!a8)=true at s10241
    simp [h0] at s10241
  have r10242 (h0 : a9=false) : False := by
    change a9=true at s10242
    simp [h0] at s10242
  have r10243 (h0 : a3=true) : False := by
    change (!a3)=true at s10243
    simp [h0] at s10243
  have r10244 (h0 : a10=false) : False := by
    change a10=true at s10244
    simp [h0] at s10244
  have r10245 (h0 : a4=true) : False := by
    change (!a4)=true at s10245
    simp [h0] at s10245
  have r10246 (h0 : a16=false) : False := by
    change a16=true at s10246
    simp [h0] at s10246
  have r10247 (h0 : a11=true) : False := by
    change (!a11)=true at s10247
    simp [h0] at s10247
  have r10248 (h0 : a17=true) : False := by
    change (!a17)=true at s10248
    simp [h0] at s10248
  have r10249 (h0 : a50=false) : False := by
    change a50=true at s10249
    simp [h0] at s10249
  have r10252 (h0 : a53=false) : False := by
    change a53=true at s10252
    simp [h0] at s10252
  have r10253 (h0 : a55=false) : False := by
    change a55=true at s10253
    simp [h0] at s10253
  have r10254 (h0 : a40=true) : False := by
    change (!a40)=true at s10254
    simp [h0] at s10254
  have r10255 (h0 : a75=true) : False := by
    change (!a75)=true at s10255
    simp [h0] at s10255
  have r10259 (h0 : a85=true) (h1 : a40=false) (h2 : a19=true) : False := by
    change ((a40 == a3) && (a40 == a19) && (a40 == (!a4)))=true at h0
    simp [h1,h2] at h0
  have r10262 (h0 : a86=true) (h1 : a44=true) (h2 : a4=false) : False := by
    change ((a44 == a4) && (a44 == a23) && (a44 == (!a5)))=true at h0
    simp [h1,h2] at h0
  have r10268 (h0 : a87=true) (h1 : a41=true) (h2 : a3=false) : False := by
    change ((a41 == a3) && (a41 == a20) && (a41 == (!a5)))=true at h0
    simp [h1,h2] at h0
  have r10275 (h0 : a88=true) (h1 : a75=false) (h2 : a19=true) : False := by
    change ((a75 == a19) && (a75 == a23) && (a75 == (!a20)))=true at h0
    simp [h1,h2] at h0
  have r10283 (h0 : a89=true) (h1 : a40=false) (h2 : a55=true) : False := by
    change ((a40 == (!a30)) && (a40 == a55) && (a40 == a31))=true at h0
    simp [h1,h2] at h0
  have r10286 (h0 : a90=true) (h1 : a44=true) (h2 : a31=true) : False := by
    change ((a44 == (!a31)) && (a44 == a59) && (a44 == a32))=true at h0
    simp [h1,h2] at h0
  have r10292 (h0 : a91=true) (h1 : a41=true) (h2 : a30=true) : False := by
    change ((a41 == (!a30)) && (a41 == a56) && (a41 == a32))=true at h0
    simp [h1,h2] at h0
  have r10299 (h0 : a92=true) (h1 : a75=false) (h2 : a55=true) : False := by
    change ((a75 == a55) && (a75 == a59) && (a75 == (!a56)))=true at h0
    simp [h1,h2] at h0
  have r10307 (h0 : a93=true) (h1 : a40=false) (h2 : a65=true) : False := by
    change ((a40 == (!a35)) && (a40 == a65) && (a40 == a36))=true at h0
    simp [h1,h2] at h0
  have r10310 (h0 : a94=true) (h1 : a44=true) (h2 : a36=true) : False := by
    change ((a44 == (!a36)) && (a44 == a69) && (a44 == a37))=true at h0
    simp [h1,h2] at h0
  have r10316 (h0 : a95=true) (h1 : a41=true) (h2 : a35=true) : False := by
    change ((a41 == (!a35)) && (a41 == a66) && (a41 == a37))=true at h0
    simp [h1,h2] at h0
  have r10323 (h0 : a96=true) (h1 : a75=false) (h2 : a65=true) : False := by
    change ((a75 == a65) && (a75 == a69) && (a75 == (!a66)))=true at h0
    simp [h1,h2] at h0
  have r10331 (h0 : a97=true) (h1 : a75=false) (h2 : a44=true) : False := by
    change ((a75 == a40) && (a75 == a44) && (a75 == (!a41)))=true at h0
    simp [h1,h2] at h0
  have r10337 (h0 : a98=true) (h1 : a76=false) (h2 : a45=true) : False := by
    change ((a76 == a40) && (a76 == a45) && (a76 == (!a42)))=true at h0
    simp [h1,h2] at h0
  have r10344 (h0 : a99=true) (h1 : a81=true) (h2 : a45=true) : False := by
    change ((a81 == a44) && (a81 == a47) && (a81 == (!a45)))=true at h0
    simp [h1,h2] at h0
  have r10350 (h0 : a100=true) (h1 : a78=true) (h2 : a42=true) : False := by
    change ((a78 == a41) && (a78 == a47) && (a78 == (!a42)))=true at h0
    simp [h1,h2] at h0
  have r10352 (h0 : a101=true) (h1 : a41=true) (h2 : a40=false) : False := by
    change ((a41 == a40) && (a41 == (!a75)) && (a41 == a44))=true at h0
    simp [h1,h2] at h0
  have r10358 (h0 : a102=true) (h1 : a42=true) (h2 : a40=false) : False := by
    change ((a42 == a40) && (a42 == (!a76)) && (a42 == a45))=true at h0
    simp [h1,h2] at h0
  have r10364 (h0 : a103=true) (h1 : a47=true) (h2 : a44=true) : False := by
    change ((a47 == (!a44)) && (a47 == a81) && (a47 == a45))=true at h0
    simp [h1,h2] at h0
  have r10374 (h0 : a104=true) (h1 : a78=true) (h2 : a76=false) : False := by
    change ((a78 == (!a75)) && (a78 == a81) && (a78 == a76))=true at h0
    simp [h1,h2] at h0
  have r10378 (h0 : a105=true) (h1 : a44=true) (h2 : a75=false) : False := by
    change ((a44 == (!a40)) && (a44 == a75) && (a44 == a41))=true at h0
    simp [h1,h2] at h0
  have r10384 (h0 : a106=true) (h1 : a45=true) (h2 : a76=false) : False := by
    change ((a45 == (!a40)) && (a45 == a76) && (a45 == a42))=true at h0
    simp [h1,h2] at h0
  have r10388 (h0 : a107=true) (h1 : a47=true) (h2 : a41=true) : False := by
    change ((a47 == (!a41)) && (a47 == a78) && (a47 == a42))=true at h0
    simp [h1,h2] at h0
  have r10394 (h0 : a108=true) (h1 : a81=true) (h2 : a75=false) : False := by
    change ((a81 == a75) && (a81 == a78) && (a81 == (!a76)))=true at h0
    simp [h1,h2] at h0
  have r10401 (h0 : a109=true) (h1 : a40=false) (h2 : a41=true) : False := by
    change ((a40 == a41) && (a40 == a75) && (a40 == (!a44)))=true at h0
    simp [h1,h2] at h0
  have r10408 (h0 : a110=true) (h1 : a45=true) (h2 : a81=true) : False := by
    change ((a45 == a44) && (a45 == (!a81)) && (a45 == a47))=true at h0
    simp [h1,h2] at h0
  have r10414 (h0 : a111=true) (h1 : a42=true) (h2 : a78=true) : False := by
    change ((a42 == a41) && (a42 == (!a78)) && (a42 == a47))=true at h0
    simp [h1,h2] at h0
  have r10423 (h0 : a112=true) (h1 : a76=false) (h2 : a78=true) : False := by
    change ((a76 == a75) && (a76 == (!a81)) && (a76 == a78))=true at h0
    simp [h1,h2] at h0
  have r10425 (h0 : a113=true) (h1 : a40=false) (h2 : a42=true) : False := by
    change ((a40 == a42) && (a40 == a76) && (a40 == (!a45)))=true at h0
    simp [h1,h2] at h0
  have r10434 (h0 : a114=true) (h1 : a44=true) (h2 : a47=true) : False := by
    change ((a44 == a45) && (a44 == a81) && (a44 == (!a47)))=true at h0
    simp [h1,h2] at h0
  have r10440 (h0 : a115=true) (h1 : a41=true) (h2 : a47=true) : False := by
    change ((a41 == a42) && (a41 == a78) && (a41 == (!a47)))=true at h0
    simp [h1,h2] at h0
  have r10445 (h0 : a116=true) (h1 : a75=false) (h2 : a81=true) : False := by
    change ((a75 == a76) && (a75 == a81) && (a75 == (!a78)))=true at h0
    simp [h1,h2] at h0
  have r10448 (h0 : a85=false) (h1 : a86=false) (h2 : a87=false) (h3 : a88=false) (h4 : a89=false) (h5 : a90=false) (h6 : a91=false) (h7 : a92=false) (h8 : a93=false) (h9 : a94=false) (h10 : a95=false) (h11 : a96=false) (h12 : a97=false) (h13 : a98=false) (h14 : a99=false) (h15 : a100=false) (h16 : a101=false) (h17 : a102=false) (h18 : a103=false) (h19 : a104=false) (h20 : a105=false) (h21 : a106=false) (h22 : a107=false) (h23 : a108=false) (h24 : a109=false) (h25 : a110=false) (h26 : a111=false) (h27 : a112=false) (h28 : a113=false) (h29 : a114=false) (h30 : a115=false) (h31 : a116=false) : False := by
    have miss : (upperWitnesses.any (witness F.turn))=false := by
      change ([a85,a86,a87,a88,a89,a90,a91,a92,a93,a94,a95,a96,a97,a98,a99,a100,a101,a102,a103,a104,a105,a106,a107,a108,a109,a110,a111,a112,a113,a114,a115,a116] : List Bool).any id=false
      simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
    simp [miss] at o10448
  have r10450 (h0 : a117=true) (h1 : a56=false) (h2 : a9=true) : False := by
    change ((a56 == a9) && (a56 == a20) && (a56 == (!a11)))=true at h0
    simp [h1,h2] at h0
  have r10456 (h0 : a118=true) (h1 : a66=false) (h2 : a14=true) : False := by
    change ((a66 == a14) && (a66 == a20) && (a66 == (!a16)))=true at h0
    simp [h1,h2] at h0
  have r10461 (h0 : a119=true) (h1 : a52=true) (h2 : a8=false) : False := by
    change ((a52 == a8) && (a52 == a16) && (a52 == (!a11)))=true at h0
    simp [h1,h2] at h0
  have r10467 (h0 : a120=true) (h1 : a50=true) (h2 : a8=false) : False := by
    change ((a50 == a8) && (a50 == a14) && (a50 == (!a9)))=true at h0
    simp [h1,h2] at h0
  have r10474 (h0 : a121=true) (h1 : a56=false) (h2 : a30=true) : False := by
    change ((a56 == a30) && (a56 == a41) && (a56 == (!a32)))=true at h0
    simp [h1,h2] at h0
  have r10480 (h0 : a122=true) (h1 : a66=false) (h2 : a35=true) : False := by
    change ((a66 == a35) && (a66 == a41) && (a66 == (!a37)))=true at h0
    simp [h1,h2] at h0
  have r10489 (h0 : a123=true) (h1 : a52=true) (h2 : a32=true) : False := by
    change ((a52 == a29) && (a52 == a37) && (a52 == (!a32)))=true at h0
    simp [h1,h2] at h0
  have r10495 (h0 : a124=true) (h1 : a50=true) (h2 : a30=true) : False := by
    change ((a50 == a29) && (a50 == a35) && (a50 == (!a30)))=true at h0
    simp [h1,h2] at h0
  have r10498 (h0 : a125=true) (h1 : a56=false) (h2 : a55=true) : False := by
    change ((a56 == a55) && (a56 == (!a75)) && (a56 == a59))=true at h0
    simp [h1,h2] at h0
  have r10504 (h0 : a126=true) (h1 : a66=false) (h2 : a65=true) : False := by
    change ((a66 == a65) && (a66 == (!a75)) && (a66 == a69))=true at h0
    simp [h1,h2] at h0
  have r10513 (h0 : a127=true) (h1 : a52=true) (h2 : a59=false) : False := by
    change ((a52 == a51) && (a52 == (!a69)) && (a52 == a59))=true at h0
    simp [h1,h2] at h0
  have r10519 (h0 : a128=true) (h1 : a50=true) (h2 : a55=true) : False := by
    change ((a50 == a51) && (a50 == a65) && (a50 == (!a55)))=true at h0
    simp [h1,h2] at h0
  have r10523 (h0 : a129=true) (h1 : a50=true) (h2 : a66=false) : False := by
    change ((a50 == a52) && (a50 == a66) && (a50 == (!a56)))=true at h0
    simp [h1,h2] at h0
  have r10530 (h0 : a130=true) (h1 : a57=false) (h2 : a78=false) : False := by
    change ((a57 == a56) && (a57 == (!a78)) && (a57 == a62))=true at h0
    simp [h1,h2] at h0
  have r10536 (h0 : a131=true) (h1 : a67=false) (h2 : a78=false) : False := by
    change ((a67 == a66) && (a67 == (!a78)) && (a67 == a72))=true at h0
    simp [h1,h2] at h0
  have r10543 (h0 : a132=true) (h1 : a53=true) (h2 : a62=false) : False := by
    change ((a53 == a52) && (a53 == (!a72)) && (a53 == a62))=true at h0
    simp [h1,h2] at h0
  have r10549 (h0 : a133=true) (h1 : a52=true) (h2 : a56=false) : False := by
    change ((a52 == a50) && (a52 == (!a66)) && (a52 == a56))=true at h0
    simp [h1,h2] at h0
  have r10552 (h0 : a134=true) (h1 : a62=false) (h2 : a56=false) : False := by
    change ((a62 == (!a56)) && (a62 == a78) && (a62 == a57))=true at h0
    simp [h1,h2] at h0
  have r10555 (h0 : a134=true) (h1 : a62=true) (h2 : a57=false) : False := by
    change ((a62 == (!a56)) && (a62 == a78) && (a62 == a57))=true at h0
    simp [h1,h2] at h0
  have r10558 (h0 : a135=true) (h1 : a72=false) (h2 : a66=false) : False := by
    change ((a72 == (!a66)) && (a72 == a78) && (a72 == a67))=true at h0
    simp [h1,h2] at h0
  have r10567 (h0 : a136=true) (h1 : a53=true) (h2 : a57=false) : False := by
    change ((a53 == a50) && (a53 == (!a67)) && (a53 == a57))=true at h0
    simp [h1,h2] at h0
  have r10570 (h0 : a137=true) (h1 : a66=false) (h2 : a50=true) : False := by
    change ((a66 == a50) && (a66 == a56) && (a66 == (!a52)))=true at h0
    simp [h1,h2] at h0
  have r10575 (h0 : a138=true) (h1 : a78=true) (h2 : a56=false) : False := by
    change ((a78 == a56) && (a78 == a62) && (a78 == (!a57)))=true at h0
    simp [h1,h2] at h0
  have r10580 (h0 : a138=true) (h1 : a78=false) (h2 : a57=false) : False := by
    change ((a78 == a56) && (a78 == a62) && (a78 == (!a57)))=true at h0
    simp [h1,h2] at h0
  have r10582 (h0 : a139=true) (h1 : a72=false) (h2 : a52=true) : False := by
    change ((a72 == a52) && (a72 == a62) && (a72 == (!a53)))=true at h0
    simp [h1,h2] at h0
  have r10588 (h0 : a140=true) (h1 : a67=false) (h2 : a50=true) : False := by
    change ((a67 == a50) && (a67 == a57) && (a67 == (!a53)))=true at h0
    simp [h1,h2] at h0
  have r10598 (h0 : a141=true) (h1 : a56=false) (h2 : a52=true) : False := by
    change ((a56 == (!a50)) && (a56 == a66) && (a56 == a52))=true at h0
    simp [h1,h2] at h0
  have r10599 (h0 : a142=true) (h1 : a78=true) (h2 : a66=false) : False := by
    change ((a78 == a66) && (a78 == a72) && (a78 == (!a67)))=true at h0
    simp [h1,h2] at h0
  have r10604 (h0 : a142=true) (h1 : a78=false) (h2 : a67=false) : False := by
    change ((a78 == a66) && (a78 == a72) && (a78 == (!a67)))=true at h0
    simp [h1,h2] at h0
  have r10605 (h0 : a143=true) (h1 : a62=true) (h2 : a52=true) : False := by
    change ((a62 == (!a52)) && (a62 == a72) && (a62 == a53))=true at h0
    simp [h1,h2] at h0
  have r10610 (h0 : a143=true) (h1 : a62=false) (h2 : a53=true) : False := by
    change ((a62 == (!a52)) && (a62 == a72) && (a62 == a53))=true at h0
    simp [h1,h2] at h0
  have r10616 (h0 : a144=true) (h1 : a57=false) (h2 : a53=true) : False := by
    change ((a57 == (!a50)) && (a57 == a67) && (a57 == a53))=true at h0
    simp [h1,h2] at h0
  have r10620 (h0 : a145=true) (h1 : a56=false) (h2 : a78=true) : False := by
    change ((a56 == a57) && (a56 == a78) && (a56 == (!a62)))=true at h0
    simp [h1,h2] at h0
  have r10622 (h0 : a145=true) (h1 : a56=false) (h2 : a62=false) : False := by
    change ((a56 == a57) && (a56 == a78) && (a56 == (!a62)))=true at h0
    simp [h1,h2] at h0
  have r10628 (h0 : a146=true) (h1 : a66=false) (h2 : a72=false) : False := by
    change ((a66 == a67) && (a66 == a78) && (a66 == (!a72)))=true at h0
    simp [h1,h2] at h0
  have r10631 (h0 : a147=true) (h1 : a52=true) (h2 : a72=false) : False := by
    change ((a52 == a53) && (a52 == a72) && (a52 == (!a62)))=true at h0
    simp [h1,h2] at h0
  have r10637 (h0 : a148=true) (h1 : a50=true) (h2 : a67=false) : False := by
    change ((a50 == a53) && (a50 == a67) && (a50 == (!a57)))=true at h0
    simp [h1,h2] at h0
  have r10641 (h0 : a117=false) (h1 : a118=false) (h2 : a119=false) (h3 : a120=false) (h4 : a121=false) (h5 : a122=false) (h6 : a123=false) (h7 : a124=false) (h8 : a125=false) (h9 : a126=false) (h10 : a127=false) (h11 : a128=false) (h12 : a129=false) (h13 : a130=false) (h14 : a131=false) (h15 : a132=false) (h16 : a133=false) (h17 : a134=false) (h18 : a135=false) (h19 : a136=false) (h20 : a137=false) (h21 : a138=false) (h22 : a139=false) (h23 : a140=false) (h24 : a141=false) (h25 : a142=false) (h26 : a143=false) (h27 : a144=false) (h28 : a145=false) (h29 : a146=false) (h30 : a147=false) (h31 : a148=false) : False := by
    have miss : (lowerWitnesses.any (witness F.turn))=false := by
      change ([a117,a118,a119,a120,a121,a122,a123,a124,a125,a126,a127,a128,a129,a130,a131,a132,a133,a134,a135,a136,a137,a138,a139,a140,a141,a142,a143,a144,a145,a146,a147,a148] : List Bool).any id=false
      simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
    simp [miss] at o10641
  have r10642 (h0 : a14=false) : False := by
    have z10242 : a9=true := force_true (fun h=>r10242 h)
    have z10221 : a22=true := force_true (fun h=>r10221 h)
    have z10238 : a18=true := force_true (fun h=>r10238 h)
    have z10237 : a13=true := force_true (fun h=>r10237 h)
    have z10241 : a8=false := force_false (fun h=>r10241 h)
    exact r619 z10241 z10221 z10242 z10238 z10237 h0
  have r10643 (h0 : a30=false) : False := by
    have z10243 : a3=false := force_false (fun h=>r10243 h)
    have z10229 : a58=true := force_true (fun h=>r10229 h)
    have z10225 : a43=true := force_true (fun h=>r10225 h)
    have z10221 : a22=true := force_true (fun h=>r10221 h)
    have z10242 : a9=true := force_true (fun h=>r10242 h)
    exact r4560 z10243 z10229 z10242 z10225 z10221 h0
  have r10644 (h0 : a35=false) : False := by
    have z10243 : a3=false := force_false (fun h=>r10243 h)
    have z10233 : a68=true := force_true (fun h=>r10233 h)
    have z10225 : a43=true := force_true (fun h=>r10225 h)
    have z10221 : a22=true := force_true (fun h=>r10221 h)
    have z10642 : a14=true := force_true (fun h=>r10642 h)
    exact r4624 z10243 z10233 z10642 z10225 z10221 h0
  have r10645 (h0 : a15=false) : False := by
    have z10244 : a10=true := force_true (fun h=>r10244 h)
    have z10222 : a25=true := force_true (fun h=>r10222 h)
    have z10238 : a18=true := force_true (fun h=>r10238 h)
    have z10237 : a13=true := force_true (fun h=>r10237 h)
    have z10241 : a8=false := force_false (fun h=>r10241 h)
    exact r667 z10241 z10222 z10244 z10238 z10237 h0
  have r10646 (h0 : a31=false) : False := by
    have z10245 : a4=false := force_false (fun h=>r10245 h)
    have z10230 : a61=true := force_true (fun h=>r10230 h)
    have z10226 : a46=true := force_true (fun h=>r10226 h)
    have z10222 : a25=true := force_true (fun h=>r10222 h)
    have z10244 : a10=true := force_true (fun h=>r10244 h)
    exact r5680 z10245 z10230 z10244 z10226 z10222 h0
  have r10647 (h0 : a36=false) : False := by
    have z10245 : a4=false := force_false (fun h=>r10245 h)
    have z10234 : a71=true := force_true (fun h=>r10234 h)
    have z10226 : a46=true := force_true (fun h=>r10226 h)
    have z10222 : a25=true := force_true (fun h=>r10222 h)
    have z10645 : a15=true := force_true (fun h=>r10645 h)
    exact r5744 z10245 z10234 z10645 z10226 z10222 h0
  have r10648 (h0 : a52=false) : False := by
    have z10247 : a11=false := force_false (fun h=>r10247 h)
    have z10235 : a73=true := force_true (fun h=>r10235 h)
    have z10231 : a63=true := force_true (fun h=>r10231 h)
    have z10223 : a27=true := force_true (fun h=>r10223 h)
    have z10246 : a16=true := force_true (fun h=>r10246 h)
    exact r7024 z10247 z10235 z10246 z10231 z10223 h0
  have r10649 (h0 : a20=true) : False := by
    have z10247 : a11=false := force_false (fun h=>r10247 h)
    have z10223 : a27=true := force_true (fun h=>r10223 h)
    have z10221 : a22=true := force_true (fun h=>r10221 h)
    have z10237 : a13=true := force_true (fun h=>r10237 h)
    have z10242 : a9=true := force_true (fun h=>r10242 h)
    exact r785 z10242 z10223 z10247 z10221 z10237 h0
  have r10650 (h0 : a23=true) : False := by
    have z10247 : a11=false := force_false (fun h=>r10247 h)
    have z10223 : a27=true := force_true (fun h=>r10223 h)
    have z10222 : a25=true := force_true (fun h=>r10222 h)
    have z10237 : a13=true := force_true (fun h=>r10237 h)
    have z10244 : a10=true := force_true (fun h=>r10244 h)
    exact r833 z10244 z10223 z10247 z10222 z10237 h0
  have r10651 (h0 : a56=true) : False := by
    have z10247 : a11=false := force_false (fun h=>r10247 h)
    have z10231 : a63=true := force_true (fun h=>r10231 h)
    have z10229 : a58=true := force_true (fun h=>r10229 h)
    have z10237 : a13=true := force_true (fun h=>r10237 h)
    have z10242 : a9=true := force_true (fun h=>r10242 h)
    exact r2716 z10242 z10231 z10247 z10229 z10237 h0
  have r10652 (h0 : a59=true) : False := by
    have z10247 : a11=false := force_false (fun h=>r10247 h)
    have z10231 : a63=true := force_true (fun h=>r10231 h)
    have z10230 : a61=true := force_true (fun h=>r10230 h)
    have z10237 : a13=true := force_true (fun h=>r10237 h)
    have z10244 : a10=true := force_true (fun h=>r10244 h)
    exact r2764 z10244 z10231 z10247 z10230 z10237 h0
  have r10653 (h0 : a21=true) : False := by
    have z10248 : a17=false := force_false (fun h=>r10248 h)
    have z10224 : a28=true := force_true (fun h=>r10224 h)
    have z10221 : a22=true := force_true (fun h=>r10221 h)
    have z10238 : a18=true := force_true (fun h=>r10238 h)
    have z10642 : a14=true := force_true (fun h=>r10642 h)
    exact r961 z10642 z10224 z10248 z10221 z10238 h0
  have r10655 (h0 : a26=true) : False := by
    have z10248 : a17=false := force_false (fun h=>r10248 h)
    have z10224 : a28=true := force_true (fun h=>r10224 h)
    have z10223 : a27=true := force_true (fun h=>r10223 h)
    have z10238 : a18=true := force_true (fun h=>r10238 h)
    have z10246 : a16=true := force_true (fun h=>r10246 h)
    exact r1025 z10246 z10224 z10248 z10223 z10238 h0
  have r10656 (h0 : a67=true) : False := by
    have z10248 : a17=false := force_false (fun h=>r10248 h)
    have z10236 : a74=true := force_true (fun h=>r10236 h)
    have z10233 : a68=true := force_true (fun h=>r10233 h)
    have z10238 : a18=true := force_true (fun h=>r10238 h)
    have z10642 : a14=true := force_true (fun h=>r10642 h)
    exact r3852 z10642 z10236 z10248 z10233 z10238 h0
  have r10658 (h0 : a72=true) : False := by
    have z10248 : a17=false := force_false (fun h=>r10248 h)
    have z10236 : a74=true := force_true (fun h=>r10236 h)
    have z10235 : a73=true := force_true (fun h=>r10235 h)
    have z10238 : a18=true := force_true (fun h=>r10238 h)
    have z10246 : a16=true := force_true (fun h=>r10246 h)
    exact r3916 z10246 z10236 z10248 z10235 z10238 h0
  have r10659 (h0 : a12=true) : False := by
    have z10248 : a17=false := force_false (fun h=>r10248 h)
    have z10224 : a28=true := force_true (fun h=>r10224 h)
    have z10238 : a18=true := force_true (fun h=>r10238 h)
    have z10237 : a13=true := force_true (fun h=>r10237 h)
    have z10241 : a8=false := force_false (fun h=>r10241 h)
    exact r715 z10241 z10224 h0 z10238 z10237 z10248
  have r10660 (h0 : a57=true) : False := by
    have z10659 : a12=false := force_false (fun h=>r10659 h)
    have z10232 : a64=true := force_true (fun h=>r10232 h)
    have z10229 : a58=true := force_true (fun h=>r10229 h)
    have z10237 : a13=true := force_true (fun h=>r10237 h)
    have z10242 : a9=true := force_true (fun h=>r10242 h)
    exact r2732 z10242 z10232 z10659 z10229 z10237 h0
  have r10662 (h0 : a65=false) : False := by
    have z10253 : a55=true := force_true (fun h=>r10253 h)
    have z10239 : a77=false := force_false (fun h=>r10239 h)
    have z10233 : a68=true := force_true (fun h=>r10233 h)
    have z10229 : a58=true := force_true (fun h=>r10229 h)
    have z10249 : a50=true := force_true (fun h=>r10249 h)
    exact r5398 z10249 z10239 z10253 z10233 z10229 h0
  have r10663 (h0 : a19=false) : False := by
    have z10255 : a75=false := force_false (fun h=>r10255 h)
    have z10242 : a9=true := force_true (fun h=>r10242 h)
    have z10651 : a56=false := force_false (fun h=>r10651 h)
    have z10649 : a20=false := force_false (fun h=>r10649 h)
    have z10253 : a55=true := force_true (fun h=>r10253 h)
    exact r4791 z10242 z10255 h0 z10651 z10649 z10253
  have r10664 (h0 : a41=false) : False := by
    have z10255 : a75=false := force_false (fun h=>r10255 h)
    have z10643 : a30=true := force_true (fun h=>r10643 h)
    have z10651 : a56=false := force_false (fun h=>r10651 h)
    have z10254 : a40=false := force_false (fun h=>r10254 h)
    have z10253 : a55=true := force_true (fun h=>r10253 h)
    exact r5111 z10643 z10255 z10254 z10651 h0 z10253
  have r10665 (h0 : a66=true) : False := by
    have z10255 : a75=false := force_false (fun h=>r10255 h)
    have z10249 : a50=true := force_true (fun h=>r10249 h)
    have z10253 : a55=true := force_true (fun h=>r10253 h)
    have z10651 : a56=false := force_false (fun h=>r10651 h)
    have z10662 : a65=true := force_true (fun h=>r10662 h)
    exact r5365 z10249 z10255 z10253 h0 z10651 z10662
  have r10666 (h0 : a44=false) : False := by
    have z10255 : a75=false := force_false (fun h=>r10255 h)
    have z10646 : a31=true := force_true (fun h=>r10646 h)
    have z10652 : a59=false := force_false (fun h=>r10652 h)
    have z10254 : a40=false := force_false (fun h=>r10254 h)
    have z10253 : a55=true := force_true (fun h=>r10253 h)
    exact r6225 z10646 z10255 z10254 z10652 h0 z10253
  have r10670 (h0 : a5=true) : False := by
    have z10664 : a41=true := force_true (fun h=>r10664 h)
    have z10649 : a20=false := force_false (fun h=>r10649 h)
    have z10243 : a3=false := force_false (fun h=>r10243 h)
    exact r10102 z10664 z10649 h0 z10243
  have r10671 (h0 : a32=false) : False := by
    have z10664 : a41=true := force_true (fun h=>r10664 h)
    have z10651 : a56=false := force_false (fun h=>r10651 h)
    have z10643 : a30=true := force_true (fun h=>r10643 h)
    exact r10161 z10651 z10664 h0 z10643
  have r10673 (h0 : a85=true) : False := by
    have z10254 : a40=false := force_false (fun h=>r10254 h)
    have z10663 : a19=true := force_true (fun h=>r10663 h)
    exact r10259 h0 z10254 z10663
  have r10674 (h0 : a86=true) : False := by
    have z10666 : a44=true := force_true (fun h=>r10666 h)
    have z10245 : a4=false := force_false (fun h=>r10245 h)
    exact r10262 h0 z10666 z10245
  have r10675 (h0 : a87=true) : False := by
    have z10664 : a41=true := force_true (fun h=>r10664 h)
    have z10243 : a3=false := force_false (fun h=>r10243 h)
    exact r10268 h0 z10664 z10243
  have r10676 (h0 : a88=true) : False := by
    have z10255 : a75=false := force_false (fun h=>r10255 h)
    have z10663 : a19=true := force_true (fun h=>r10663 h)
    exact r10275 h0 z10255 z10663
  have r10677 (h0 : a89=true) : False := by
    have z10254 : a40=false := force_false (fun h=>r10254 h)
    have z10253 : a55=true := force_true (fun h=>r10253 h)
    exact r10283 h0 z10254 z10253
  have r10678 (h0 : a90=true) : False := by
    have z10666 : a44=true := force_true (fun h=>r10666 h)
    have z10646 : a31=true := force_true (fun h=>r10646 h)
    exact r10286 h0 z10666 z10646
  have r10679 (h0 : a91=true) : False := by
    have z10664 : a41=true := force_true (fun h=>r10664 h)
    have z10643 : a30=true := force_true (fun h=>r10643 h)
    exact r10292 h0 z10664 z10643
  have r10680 (h0 : a92=true) : False := by
    have z10255 : a75=false := force_false (fun h=>r10255 h)
    have z10253 : a55=true := force_true (fun h=>r10253 h)
    exact r10299 h0 z10255 z10253
  have r10681 (h0 : a93=true) : False := by
    have z10254 : a40=false := force_false (fun h=>r10254 h)
    have z10662 : a65=true := force_true (fun h=>r10662 h)
    exact r10307 h0 z10254 z10662
  have r10682 (h0 : a94=true) : False := by
    have z10666 : a44=true := force_true (fun h=>r10666 h)
    have z10647 : a36=true := force_true (fun h=>r10647 h)
    exact r10310 h0 z10666 z10647
  have r10683 (h0 : a95=true) : False := by
    have z10664 : a41=true := force_true (fun h=>r10664 h)
    have z10644 : a35=true := force_true (fun h=>r10644 h)
    exact r10316 h0 z10664 z10644
  have r10684 (h0 : a96=true) : False := by
    have z10255 : a75=false := force_false (fun h=>r10255 h)
    have z10662 : a65=true := force_true (fun h=>r10662 h)
    exact r10323 h0 z10255 z10662
  have r10685 (h0 : a97=true) : False := by
    have z10255 : a75=false := force_false (fun h=>r10255 h)
    have z10666 : a44=true := force_true (fun h=>r10666 h)
    exact r10331 h0 z10255 z10666
  have r10689 (h0 : a101=true) : False := by
    have z10664 : a41=true := force_true (fun h=>r10664 h)
    have z10254 : a40=false := force_false (fun h=>r10254 h)
    exact r10352 h0 z10664 z10254
  have r10690 (h0 : a102=true) (h1 : a42=true) : False := by
    have z10254 : a40=false := force_false (fun h=>r10254 h)
    exact r10358 h0 h1 z10254
  have r10691 (h0 : a103=true) (h1 : a47=true) : False := by
    have z10666 : a44=true := force_true (fun h=>r10666 h)
    exact r10364 h0 h1 z10666
  have r10693 (h0 : a105=true) : False := by
    have z10666 : a44=true := force_true (fun h=>r10666 h)
    have z10255 : a75=false := force_false (fun h=>r10255 h)
    exact r10378 h0 z10666 z10255
  have r10695 (h0 : a107=true) (h1 : a47=true) : False := by
    have z10664 : a41=true := force_true (fun h=>r10664 h)
    exact r10388 h0 h1 z10664
  have r10696 (h0 : a108=true) (h1 : a81=true) : False := by
    have z10255 : a75=false := force_false (fun h=>r10255 h)
    exact r10394 h0 h1 z10255
  have r10697 (h0 : a109=true) : False := by
    have z10254 : a40=false := force_false (fun h=>r10254 h)
    have z10664 : a41=true := force_true (fun h=>r10664 h)
    exact r10401 h0 z10254 z10664
  have r10701 (h0 : a113=true) (h1 : a42=true) : False := by
    have z10254 : a40=false := force_false (fun h=>r10254 h)
    exact r10425 h0 z10254 h1
  have r10706 (h0 : a114=true) (h1 : a47=true) : False := by
    have z10666 : a44=true := force_true (fun h=>r10666 h)
    exact r10434 h0 z10666 h1
  have r10709 (h0 : a115=true) (h1 : a47=true) : False := by
    have z10664 : a41=true := force_true (fun h=>r10664 h)
    exact r10440 h0 z10664 h1
  have r10711 (h0 : a116=true) (h1 : a81=true) : False := by
    have z10255 : a75=false := force_false (fun h=>r10255 h)
    exact r10445 h0 z10255 h1
  have r10713 (h0 : a98=false) (h1 : a99=false) (h2 : a100=false) (h3 : a102=false) (h4 : a103=false) (h5 : a104=false) (h6 : a106=false) (h7 : a107=false) (h8 : a108=false) (h9 : a110=false) (h10 : a111=false) (h11 : a112=false) (h12 : a113=false) (h13 : a114=false) (h14 : a115=false) (h15 : a116=false) : False := by
    have z10673 : a85=false := force_false (fun h=>r10673 h)
    have z10674 : a86=false := force_false (fun h=>r10674 h)
    have z10675 : a87=false := force_false (fun h=>r10675 h)
    have z10676 : a88=false := force_false (fun h=>r10676 h)
    have z10677 : a89=false := force_false (fun h=>r10677 h)
    have z10678 : a90=false := force_false (fun h=>r10678 h)
    have z10679 : a91=false := force_false (fun h=>r10679 h)
    have z10680 : a92=false := force_false (fun h=>r10680 h)
    have z10681 : a93=false := force_false (fun h=>r10681 h)
    have z10682 : a94=false := force_false (fun h=>r10682 h)
    have z10683 : a95=false := force_false (fun h=>r10683 h)
    have z10684 : a96=false := force_false (fun h=>r10684 h)
    have z10685 : a97=false := force_false (fun h=>r10685 h)
    have z10689 : a101=false := force_false (fun h=>r10689 h)
    have z10693 : a105=false := force_false (fun h=>r10693 h)
    have z10697 : a109=false := force_false (fun h=>r10697 h)
    exact r10448 z10673 z10674 z10675 z10676 z10677 z10678 z10679 z10680 z10681 z10682 z10683 z10684 z10685 h0 h1 h2 z10689 h3 h4 h5 z10693 h6 h7 h8 z10697 h9 h10 h11 h12 h13 h14 h15
  have r10714 (h0 : a117=true) : False := by
    have z10651 : a56=false := force_false (fun h=>r10651 h)
    have z10242 : a9=true := force_true (fun h=>r10242 h)
    exact r10450 h0 z10651 z10242
  have r10715 (h0 : a118=true) : False := by
    have z10665 : a66=false := force_false (fun h=>r10665 h)
    have z10642 : a14=true := force_true (fun h=>r10642 h)
    exact r10456 h0 z10665 z10642
  have r10716 (h0 : a119=true) : False := by
    have z10648 : a52=true := force_true (fun h=>r10648 h)
    have z10241 : a8=false := force_false (fun h=>r10241 h)
    exact r10461 h0 z10648 z10241
  have r10717 (h0 : a120=true) : False := by
    have z10249 : a50=true := force_true (fun h=>r10249 h)
    have z10241 : a8=false := force_false (fun h=>r10241 h)
    exact r10467 h0 z10249 z10241
  have r10718 (h0 : a121=true) : False := by
    have z10651 : a56=false := force_false (fun h=>r10651 h)
    have z10643 : a30=true := force_true (fun h=>r10643 h)
    exact r10474 h0 z10651 z10643
  have r10719 (h0 : a122=true) : False := by
    have z10665 : a66=false := force_false (fun h=>r10665 h)
    have z10644 : a35=true := force_true (fun h=>r10644 h)
    exact r10480 h0 z10665 z10644
  have r10721 (h0 : a123=true) : False := by
    have z10648 : a52=true := force_true (fun h=>r10648 h)
    have z10671 : a32=true := force_true (fun h=>r10671 h)
    exact r10489 h0 z10648 z10671
  have r10723 (h0 : a124=true) : False := by
    have z10249 : a50=true := force_true (fun h=>r10249 h)
    have z10643 : a30=true := force_true (fun h=>r10643 h)
    exact r10495 h0 z10249 z10643
  have r10724 (h0 : a125=true) : False := by
    have z10651 : a56=false := force_false (fun h=>r10651 h)
    have z10253 : a55=true := force_true (fun h=>r10253 h)
    exact r10498 h0 z10651 z10253
  have r10725 (h0 : a126=true) : False := by
    have z10665 : a66=false := force_false (fun h=>r10665 h)
    have z10662 : a65=true := force_true (fun h=>r10662 h)
    exact r10504 h0 z10665 z10662
  have r10726 (h0 : a127=true) : False := by
    have z10648 : a52=true := force_true (fun h=>r10648 h)
    have z10652 : a59=false := force_false (fun h=>r10652 h)
    exact r10513 h0 z10648 z10652
  have r10727 (h0 : a128=true) : False := by
    have z10249 : a50=true := force_true (fun h=>r10249 h)
    have z10253 : a55=true := force_true (fun h=>r10253 h)
    exact r10519 h0 z10249 z10253
  have r10728 (h0 : a129=true) : False := by
    have z10249 : a50=true := force_true (fun h=>r10249 h)
    have z10665 : a66=false := force_false (fun h=>r10665 h)
    exact r10523 h0 z10249 z10665
  have r10729 (h0 : a130=true) (h1 : a78=false) : False := by
    have z10660 : a57=false := force_false (fun h=>r10660 h)
    exact r10530 h0 z10660 h1
  have r10731 (h0 : a131=true) (h1 : a78=false) : False := by
    have z10656 : a67=false := force_false (fun h=>r10656 h)
    exact r10536 h0 z10656 h1
  have r10732 (h0 : a132=true) (h1 : a62=false) : False := by
    have z10252 : a53=true := force_true (fun h=>r10252 h)
    exact r10543 h0 z10252 h1
  have r10733 (h0 : a133=true) : False := by
    have z10648 : a52=true := force_true (fun h=>r10648 h)
    have z10651 : a56=false := force_false (fun h=>r10651 h)
    exact r10549 h0 z10648 z10651
  have r10734 (h0 : a134=true) (h1 : a62=false) : False := by
    have z10651 : a56=false := force_false (fun h=>r10651 h)
    exact r10552 h0 h1 z10651
  have r10735 (h0 : a134=true) (h1 : a62=true) : False := by
    have z10660 : a57=false := force_false (fun h=>r10660 h)
    exact r10555 h0 h1 z10660
  have r10736 (h0 : a135=true) : False := by
    have z10658 : a72=false := force_false (fun h=>r10658 h)
    have z10665 : a66=false := force_false (fun h=>r10665 h)
    exact r10558 h0 z10658 z10665
  have r10737 (h0 : a136=true) : False := by
    have z10252 : a53=true := force_true (fun h=>r10252 h)
    have z10660 : a57=false := force_false (fun h=>r10660 h)
    exact r10567 h0 z10252 z10660
  have r10738 (h0 : a137=true) : False := by
    have z10665 : a66=false := force_false (fun h=>r10665 h)
    have z10249 : a50=true := force_true (fun h=>r10249 h)
    exact r10570 h0 z10665 z10249
  have r10739 (h0 : a138=true) (h1 : a78=true) : False := by
    have z10651 : a56=false := force_false (fun h=>r10651 h)
    exact r10575 h0 h1 z10651
  have r10740 (h0 : a138=true) (h1 : a78=false) : False := by
    have z10660 : a57=false := force_false (fun h=>r10660 h)
    exact r10580 h0 h1 z10660
  have r10741 (h0 : a139=true) : False := by
    have z10658 : a72=false := force_false (fun h=>r10658 h)
    have z10648 : a52=true := force_true (fun h=>r10648 h)
    exact r10582 h0 z10658 z10648
  have r10742 (h0 : a140=true) : False := by
    have z10656 : a67=false := force_false (fun h=>r10656 h)
    have z10249 : a50=true := force_true (fun h=>r10249 h)
    exact r10588 h0 z10656 z10249
  have r10743 (h0 : a141=true) : False := by
    have z10651 : a56=false := force_false (fun h=>r10651 h)
    have z10648 : a52=true := force_true (fun h=>r10648 h)
    exact r10598 h0 z10651 z10648
  have r10744 (h0 : a142=true) (h1 : a78=true) : False := by
    have z10665 : a66=false := force_false (fun h=>r10665 h)
    exact r10599 h0 h1 z10665
  have r10746 (h0 : a142=true) (h1 : a78=false) : False := by
    have z10656 : a67=false := force_false (fun h=>r10656 h)
    exact r10604 h0 h1 z10656
  have r10747 (h0 : a143=true) (h1 : a62=true) : False := by
    have z10648 : a52=true := force_true (fun h=>r10648 h)
    exact r10605 h0 h1 z10648
  have r10749 (h0 : a143=true) (h1 : a62=false) : False := by
    have z10252 : a53=true := force_true (fun h=>r10252 h)
    exact r10610 h0 h1 z10252
  have r10750 (h0 : a144=true) : False := by
    have z10660 : a57=false := force_false (fun h=>r10660 h)
    have z10252 : a53=true := force_true (fun h=>r10252 h)
    exact r10616 h0 z10660 z10252
  have r10751 (h0 : a145=true) (h1 : a78=true) : False := by
    have z10651 : a56=false := force_false (fun h=>r10651 h)
    exact r10620 h0 z10651 h1
  have r10752 (h0 : a145=true) (h1 : a62=false) : False := by
    have z10651 : a56=false := force_false (fun h=>r10651 h)
    exact r10622 h0 z10651 h1
  have r10754 (h0 : a146=true) : False := by
    have z10665 : a66=false := force_false (fun h=>r10665 h)
    have z10658 : a72=false := force_false (fun h=>r10658 h)
    exact r10628 h0 z10665 z10658
  have r10755 (h0 : a147=true) : False := by
    have z10648 : a52=true := force_true (fun h=>r10648 h)
    have z10658 : a72=false := force_false (fun h=>r10658 h)
    exact r10631 h0 z10648 z10658
  have r10756 (h0 : a148=true) : False := by
    have z10249 : a50=true := force_true (fun h=>r10249 h)
    have z10656 : a67=false := force_false (fun h=>r10656 h)
    exact r10637 h0 z10249 z10656
  have r10757 (h0 : a130=false) (h1 : a131=false) (h2 : a132=false) (h3 : a134=false) (h4 : a138=false) (h5 : a142=false) (h6 : a143=false) (h7 : a145=false) : False := by
    have z10714 : a117=false := force_false (fun h=>r10714 h)
    have z10715 : a118=false := force_false (fun h=>r10715 h)
    have z10716 : a119=false := force_false (fun h=>r10716 h)
    have z10717 : a120=false := force_false (fun h=>r10717 h)
    have z10718 : a121=false := force_false (fun h=>r10718 h)
    have z10719 : a122=false := force_false (fun h=>r10719 h)
    have z10721 : a123=false := force_false (fun h=>r10721 h)
    have z10723 : a124=false := force_false (fun h=>r10723 h)
    have z10724 : a125=false := force_false (fun h=>r10724 h)
    have z10725 : a126=false := force_false (fun h=>r10725 h)
    have z10726 : a127=false := force_false (fun h=>r10726 h)
    have z10727 : a128=false := force_false (fun h=>r10727 h)
    have z10728 : a129=false := force_false (fun h=>r10728 h)
    have z10733 : a133=false := force_false (fun h=>r10733 h)
    have z10736 : a135=false := force_false (fun h=>r10736 h)
    have z10737 : a136=false := force_false (fun h=>r10737 h)
    have z10738 : a137=false := force_false (fun h=>r10738 h)
    have z10741 : a139=false := force_false (fun h=>r10741 h)
    have z10742 : a140=false := force_false (fun h=>r10742 h)
    have z10743 : a141=false := force_false (fun h=>r10743 h)
    have z10750 : a144=false := force_false (fun h=>r10750 h)
    have z10754 : a146=false := force_false (fun h=>r10754 h)
    have z10755 : a147=false := force_false (fun h=>r10755 h)
    have z10756 : a148=false := force_false (fun h=>r10756 h)
    exact r10641 z10714 z10715 z10716 z10717 z10718 z10719 z10721 z10723 z10724 z10725 z10726 z10727 z10728 h0 h1 h2 z10733 h3 z10736 z10737 z10738 h4 z10741 z10742 z10743 h5 h6 z10750 h7 z10754 z10755 z10756
  have r10758 (h0 : a145=true) : False := by
    have z10651 : a56=false := force_false (fun h=>r10651 h)
    have z10655 : a26=false := force_false (fun h=>r10655 h)
    have z10649 : a20=false := force_false (fun h=>r10649 h)
    have z10247 : a11=false := force_false (fun h=>r10247 h)
    have z10751 : a78=false := force_false (fun h=>r10751 h0 h)
    have z10752 : a62=true := force_true (fun h=>r10752 h0 h)
    exact r7049 z10247 z10751 z10649 z10752 z10655 z10651
  have r10759 (h0 : a143=true) : False := by
    have z10747 : a62=false := force_false (fun h=>r10747 h0 h)
    exact r10749 h0 z10747
  have r10760 (h0 : a142=true) : False := by
    have z10744 : a78=false := force_false (fun h=>r10744 h0 h)
    exact r10746 h0 z10744
  have r10761 (h0 : a138=true) : False := by
    have z10739 : a78=false := force_false (fun h=>r10739 h0 h)
    exact r10740 h0 z10739
  have r10762 (h0 : a134=true) : False := by
    have z10734 : a62=true := force_true (fun h=>r10734 h0 h)
    exact r10735 h0 z10734
  have r10763 (h0 : a62=true) : False := by
    have z10671 : a32=true := force_true (fun h=>r10671 h)
    have z10651 : a56=false := force_false (fun h=>r10651 h)
    have z10652 : a59=false := force_false (fun h=>r10652 h)
    have z10655 : a26=false := force_false (fun h=>r10655 h)
    have z10650 : a23=false := force_false (fun h=>r10650 h)
    have z10247 : a11=false := force_false (fun h=>r10247 h)
    have z10240 : a1=false := force_false (fun h=>r10240 h)
    have z10659 : a12=false := force_false (fun h=>r10659 h)
    have z10664 : a41=true := force_true (fun h=>r10664 h)
    have z10243 : a3=false := force_false (fun h=>r10243 h)
    have z10666 : a44=true := force_true (fun h=>r10666 h)
    have z10670 : a5=false := force_false (fun h=>r10670 h)
    have z10245 : a4=false := force_false (fun h=>r10245 h)
    have z10255 : a75=false := force_false (fun h=>r10255 h)
    have z10653 : a21=false := force_false (fun h=>r10653 h)
    have z10663 : a19=true := force_true (fun h=>r10663 h)
    have z10649 : a20=false := force_false (fun h=>r10649 h)
    have z2443 : a33=true := force_true (fun h=>r2443 z10240 h0 z10247 h z10659 z10671)
    have z6781 : a47=true := force_true (fun h=>r6781 z10670 h0 z10247 h z10655 z10671)
    have z7049 : a78=true := force_true (fun h=>r7049 z10247 h z10649 h0 z10655 z10651)
    have z7081 : a81=true := force_true (fun h=>r7081 z10247 h z10650 h0 z10655 z10652)
    have z10090 : a6=false := force_false (fun h=>r10090 z2443 z10659 h z10240)
    have z1571 : a42=true := force_true (fun h=>r1571 z10243 z6781 z10670 h z10090 z10664)
    have z1619 : a45=true := force_true (fun h=>r1619 z10245 z6781 z10670 h z10090 z10666)
    have z10691 : a103=false := force_false (fun h=>r10691 h z6781)
    have z10695 : a107=false := force_false (fun h=>r10695 h z6781)
    have z10706 : a114=false := force_false (fun h=>r10706 h z6781)
    have z10709 : a115=false := force_false (fun h=>r10709 h z6781)
    have z4987 : a76=false := force_false (fun h=>r4987 z10663 z7049 z10649 h z10653 z10255)
    have z10350 : a100=false := force_false (fun h=>r10350 h z7049 z1571)
    have z10374 : a104=false := force_false (fun h=>r10374 h z7049 z4987)
    have z10344 : a99=false := force_false (fun h=>r10344 h z7081 z1619)
    have z10696 : a108=false := force_false (fun h=>r10696 h z7081)
    have z10711 : a116=false := force_false (fun h=>r10711 h z7081)
    have z10690 : a102=false := force_false (fun h=>r10690 h z1571)
    have z10414 : a111=false := force_false (fun h=>r10414 h z1571 z7049)
    have z10701 : a113=false := force_false (fun h=>r10701 h z1571)
    have z10384 : a106=false := force_false (fun h=>r10384 h z1619 z4987)
    have z10408 : a110=false := force_false (fun h=>r10408 h z1619 z7081)
    have z10337 : a98=false := force_false (fun h=>r10337 h z4987 z1619)
    have z10423 : a112=false := force_false (fun h=>r10423 h z4987 z7049)
    exact r10713 z10337 z10344 z10350 z10690 z10691 z10374 z10384 z10695 z10696 z10408 z10414 z10423 z10701 z10706 z10709 z10711
  have r10764 (h0 : a132=true) : False := by
    have z10763 : a62=false := force_false (fun h=>r10763 h)
    exact r10732 h0 z10763
  have r10765 (h0 : a78=true) : False := by
    have z10243 : a3=false := force_false (fun h=>r10243 h)
    have z10653 : a21=false := force_false (fun h=>r10653 h)
    have z10663 : a19=true := force_true (fun h=>r10663 h)
    have z10664 : a41=true := force_true (fun h=>r10664 h)
    have z10670 : a5=false := force_false (fun h=>r10670 h)
    have z10255 : a75=false := force_false (fun h=>r10255 h)
    have z10655 : a26=false := force_false (fun h=>r10655 h)
    have z10649 : a20=false := force_false (fun h=>r10649 h)
    have z10650 : a23=false := force_false (fun h=>r10650 h)
    have z10254 : a40=false := force_false (fun h=>r10254 h)
    have z10225 : a43=true := force_true (fun h=>r10225 h)
    have z10226 : a46=true := force_true (fun h=>r10226 h)
    have z10228 : a49=true := force_true (fun h=>r10228 h)
    have z4683 : a42=true := force_true (fun h=>r4683 z10243 h0 z10649 h z10653 z10664)
    have z4987 : a76=false := force_false (fun h=>r4987 z10663 h0 z10649 h z10653 z10255)
    have z6893 : a47=true := force_true (fun h=>r6893 z10670 h0 z10649 h z10655 z10664)
    have z7225 : a81=true := force_true (fun h=>r7225 z10649 h z10650 h0 z10655 z10255)
    have z10350 : a100=false := force_false (fun h=>r10350 h h0 z4683)
    have z10374 : a104=false := force_false (fun h=>r10374 h h0 z4987)
    have z2203 : a45=true := force_true (fun h=>r2203 z10254 z10228 z4683 z10226 z10225 h)
    have z10690 : a102=false := force_false (fun h=>r10690 h z4683)
    have z10414 : a111=false := force_false (fun h=>r10414 h z4683 h0)
    have z10701 : a113=false := force_false (fun h=>r10701 h z4683)
    have z10337 : a98=false := force_false (fun h=>r10337 h z4987 z2203)
    have z10423 : a112=false := force_false (fun h=>r10423 h z4987 h0)
    have z10691 : a103=false := force_false (fun h=>r10691 h z6893)
    have z10695 : a107=false := force_false (fun h=>r10695 h z6893)
    have z10706 : a114=false := force_false (fun h=>r10706 h z6893)
    have z10709 : a115=false := force_false (fun h=>r10709 h z6893)
    have z10344 : a99=false := force_false (fun h=>r10344 h z7225 z2203)
    have z10696 : a108=false := force_false (fun h=>r10696 h z7225)
    have z10711 : a116=false := force_false (fun h=>r10711 h z7225)
    have z10384 : a106=false := force_false (fun h=>r10384 h z2203 z4987)
    have z10408 : a110=false := force_false (fun h=>r10408 h z2203 z7225)
    exact r10713 z10337 z10344 z10350 z10690 z10691 z10374 z10384 z10695 z10696 z10408 z10414 z10423 z10701 z10706 z10709 z10711
  have r10770 (h0 : a130=true) : False := by
    have z10765 : a78=false := force_false (fun h=>r10765 h)
    exact r10729 h0 z10765
  have r10771 (h0 : a131=true) : False := by
    have z10765 : a78=false := force_false (fun h=>r10765 h)
    exact r10731 h0 z10765
  have r10772 : False := by
    have z10770 : a130=false := force_false (fun h=>r10770 h)
    have z10771 : a131=false := force_false (fun h=>r10771 h)
    have z10764 : a132=false := force_false (fun h=>r10764 h)
    have z10762 : a134=false := force_false (fun h=>r10762 h)
    have z10761 : a138=false := force_false (fun h=>r10761 h)
    have z10760 : a142=false := force_false (fun h=>r10760 h)
    have z10759 : a143=false := force_false (fun h=>r10759 h)
    have z10758 : a145=false := force_false (fun h=>r10758 h)
    exact r10757 z10770 z10771 z10764 z10762 z10761 z10760 z10759 z10758
  exact r10772

end
end ConvexHoles.DoubleRun
