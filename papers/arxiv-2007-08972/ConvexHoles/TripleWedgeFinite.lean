import ConvexHoles.TripleWedgeSigns
namespace ConvexHoles
set_option maxHeartbeats 1600000
private theorem order_cuvsxyz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 0 1 2 4 5 6 3) :
    InEitherTriangle (extendSigns σ) 5 4 6 3 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p3 := pack 0 1 3 4 (by decide) (by decide) (by decide)
  have p4 := pack 0 1 3 6 (by decide) (by decide) (by decide)
  have p5 := pack 0 1 2 3 (by decide) (by decide) (by decide)
  have p6 := pack 0 1 2 4 (by decide) (by decide) (by decide)
  have p7 := pack 0 1 2 5 (by decide) (by decide) (by decide)
  have p8 := pack 0 1 2 6 (by decide) (by decide) (by decide)
  have p9 := pack 0 2 3 4 (by decide) (by decide) (by decide)
  have p10 := pack 0 2 3 6 (by decide) (by decide) (by decide)
  have p11 := pack 3 4 5 6 (by decide) (by decide) (by decide)
  have p12 := pack 1 3 4 6 (by decide) (by decide) (by decide)
  have p13 := pack 1 3 5 6 (by decide) (by decide) (by decide)
  have p14 := pack 1 2 3 6 (by decide) (by decide) (by decide)
  have p15 := pack 1 4 5 6 (by decide) (by decide) (by decide)
  have p16 := pack 2 3 4 6 (by decide) (by decide) (by decide)
  have p17 := pack 2 3 5 6 (by decide) (by decide) (by decide)
  have p18 := pack 2 4 5 6 (by decide) (by decide) (by decide)
  have s19 := h.sector 0 4 5 2 1 6 3 (by decide)
  have s20 := h.sector 0 4 5 2 1 6 1 (by decide)
  have s21 := h.sector 1 4 2 0 5 6 3 (by decide)
  have s22 := h.sector 1 4 2 0 5 6 5 (by decide)
  have s23 := h.sector 1 5 4 0 2 6 3 (by decide)
  have s24 := h.sector 1 5 4 0 2 6 2 (by decide)
  have s25 := h.sector 1 6 5 4 0 2 0 (by decide)
  have s26 := h.sector 2 0 1 4 5 6 3 (by decide)
  have s27 := h.sector 2 0 1 4 5 6 5 (by decide)
  have s28 := h.sector 2 4 5 6 0 1 0 (by decide)
  have s29 := h.sector 2 4 5 6 0 1 3 (by decide)
  have s30 := h.sector 2 4 6 5 0 1 0 (by decide)
  have s31 := h.sector 2 4 6 5 0 1 3 (by decide)
  have s32 := h.sector 4 5 6 2 0 1 0 (by decide)
  have s33 := h.sector 4 5 6 2 0 1 3 (by decide)
  have s34 := h.sector 5 6 4 1 0 2 0 (by decide)
  have s35 := h.sector 5 6 4 1 0 2 3 (by decide)
  have s36 := h.sector 6 5 4 1 0 2 0 (by decide)
  have s37 := h.sector 6 5 4 1 0 2 3 (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  grind (splits := 512)

private theorem order_cuvxsyz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 0 1 2 3 5 6 4) :
    InEitherTriangle (extendSigns σ) 5 3 6 4 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p3 := pack 0 1 4 5 (by decide) (by decide) (by decide)
  have p4 := pack 0 1 4 6 (by decide) (by decide) (by decide)
  have p5 := pack 0 1 2 3 (by decide) (by decide) (by decide)
  have p6 := pack 0 1 2 5 (by decide) (by decide) (by decide)
  have p7 := pack 0 1 2 6 (by decide) (by decide) (by decide)
  have p8 := pack 0 1 3 4 (by decide) (by decide) (by decide)
  have p9 := pack 0 2 4 5 (by decide) (by decide) (by decide)
  have p10 := pack 0 2 4 6 (by decide) (by decide) (by decide)
  have p11 := pack 0 2 3 4 (by decide) (by decide) (by decide)
  have p12 := pack 0 3 4 5 (by decide) (by decide) (by decide)
  have p13 := pack 0 3 4 6 (by decide) (by decide) (by decide)
  have p14 := pack 1 4 5 6 (by decide) (by decide) (by decide)
  have p15 := pack 1 3 4 6 (by decide) (by decide) (by decide)
  have p16 := pack 1 3 5 6 (by decide) (by decide) (by decide)
  have p17 := pack 2 4 5 6 (by decide) (by decide) (by decide)
  have p18 := pack 2 3 4 5 (by decide) (by decide) (by decide)
  have p19 := pack 2 3 4 6 (by decide) (by decide) (by decide)
  have p20 := pack 2 3 5 6 (by decide) (by decide) (by decide)
  have p21 := pack 3 4 5 6 (by decide) (by decide) (by decide)
  have s22 := h.sector 0 1 3 2 5 6 4 (by decide)
  have s23 := h.sector 0 1 3 2 5 6 5 (by decide)
  have s24 := h.sector 0 3 5 2 1 6 4 (by decide)
  have s25 := h.sector 0 3 5 2 1 6 1 (by decide)
  have s26 := h.sector 1 6 3 0 2 5 4 (by decide)
  have s27 := h.sector 1 6 3 0 2 5 2 (by decide)
  have s28 := h.sector 1 6 5 3 0 2 0 (by decide)
  have s29 := h.sector 2 0 1 3 5 6 4 (by decide)
  have s30 := h.sector 2 0 1 3 5 6 5 (by decide)
  have s31 := h.sector 2 3 5 6 0 1 0 (by decide)
  have s32 := h.sector 2 3 5 6 0 1 4 (by decide)
  have s33 := h.sector 2 3 6 5 0 1 0 (by decide)
  have s34 := h.sector 2 3 6 5 0 1 4 (by decide)
  have s35 := h.sector 3 0 1 6 2 5 4 (by decide)
  have s36 := h.sector 3 0 1 6 2 5 2 (by decide)
  have s37 := h.sector 3 1 6 5 0 2 0 (by decide)
  have s38 := h.sector 3 1 6 5 0 2 4 (by decide)
  have s39 := h.sector 3 5 6 2 0 1 0 (by decide)
  have s40 := h.sector 3 6 5 2 0 1 0 (by decide)
  have s41 := h.sector 5 2 0 3 1 6 4 (by decide)
  have s42 := h.sector 5 2 0 3 1 6 1 (by decide)
  have s43 := h.sector 5 6 3 1 0 2 0 (by decide)
  have s44 := h.sector 5 6 3 1 0 2 4 (by decide)
  have s45 := h.sector 6 5 3 1 0 2 0 (by decide)
  have s46 := h.sector 6 5 3 1 0 2 4 (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  grind (splits := 512)

private theorem order_cuvxysz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 0 1 2 3 4 6 5) :
    InEitherTriangle (extendSigns σ) 4 3 6 5 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p3 := pack 0 1 5 6 (by decide) (by decide) (by decide)
  have p4 := pack 0 1 2 3 (by decide) (by decide) (by decide)
  have p5 := pack 0 1 2 4 (by decide) (by decide) (by decide)
  have p6 := pack 0 1 2 6 (by decide) (by decide) (by decide)
  have p7 := pack 0 2 5 6 (by decide) (by decide) (by decide)
  have p8 := pack 1 3 5 6 (by decide) (by decide) (by decide)
  have p9 := pack 1 3 4 6 (by decide) (by decide) (by decide)
  have p10 := pack 1 4 5 6 (by decide) (by decide) (by decide)
  have p11 := pack 2 3 5 6 (by decide) (by decide) (by decide)
  have p12 := pack 2 3 4 6 (by decide) (by decide) (by decide)
  have p13 := pack 2 4 5 6 (by decide) (by decide) (by decide)
  have p14 := pack 3 4 5 6 (by decide) (by decide) (by decide)
  have s15 := h.sector 1 4 6 3 0 2 0 (by decide)
  have s16 := h.sector 1 6 4 3 0 2 0 (by decide)
  have s17 := h.sector 2 3 4 6 0 1 0 (by decide)
  have s18 := h.sector 2 3 4 6 0 1 5 (by decide)
  have s19 := h.sector 3 0 1 4 2 6 5 (by decide)
  have s20 := h.sector 3 0 1 4 2 6 2 (by decide)
  have s21 := h.sector 3 0 1 6 2 4 5 (by decide)
  have s22 := h.sector 3 0 1 6 2 4 2 (by decide)
  have s23 := h.sector 3 4 6 2 0 1 0 (by decide)
  have s24 := h.sector 3 6 4 2 0 1 0 (by decide)
  have s25 := h.sector 4 2 0 3 1 6 5 (by decide)
  have s26 := h.sector 4 2 0 3 1 6 1 (by decide)
  have s27 := h.sector 4 3 1 6 0 2 0 (by decide)
  have s28 := h.sector 4 3 1 6 0 2 5 (by decide)
  have s29 := h.sector 6 2 0 3 1 4 5 (by decide)
  have s30 := h.sector 6 2 0 3 1 4 1 (by decide)
  have s31 := h.sector 6 2 3 4 0 1 0 (by decide)
  have s32 := h.sector 6 2 3 4 0 1 5 (by decide)
  have s33 := h.sector 6 4 3 1 0 2 0 (by decide)
  have s34 := h.sector 6 4 3 1 0 2 5 (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  cases h₁ : σ 3 4 5 <;> cases h₂ : σ 3 4 6 <;> cases h₃ : σ 3 5 6 <;>
    cases h₄ : σ 4 5 6 <;> first
      | grind (splits := 512)
      | cases h₅ : σ 1 2 5 <;> cases h₆ : σ 0 3 5 <;> grind (splits := 512)

private theorem order_cvusxyz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 0 2 1 4 5 6 3) :
    InEitherTriangle (extendSigns σ) 5 4 6 3 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p3 := pack 0 2 3 4 (by decide) (by decide) (by decide)
  have p4 := pack 0 2 3 6 (by decide) (by decide) (by decide)
  have p5 := pack 0 1 3 4 (by decide) (by decide) (by decide)
  have p6 := pack 0 1 3 6 (by decide) (by decide) (by decide)
  have p7 := pack 0 1 2 4 (by decide) (by decide) (by decide)
  have p8 := pack 0 1 2 5 (by decide) (by decide) (by decide)
  have p9 := pack 0 1 2 6 (by decide) (by decide) (by decide)
  have p10 := pack 3 4 5 6 (by decide) (by decide) (by decide)
  have p11 := pack 2 3 4 5 (by decide) (by decide) (by decide)
  have p12 := pack 2 3 4 6 (by decide) (by decide) (by decide)
  have p13 := pack 2 3 5 6 (by decide) (by decide) (by decide)
  have p14 := pack 2 4 5 6 (by decide) (by decide) (by decide)
  have p15 := pack 1 3 4 6 (by decide) (by decide) (by decide)
  have p16 := pack 1 3 5 6 (by decide) (by decide) (by decide)
  have p17 := pack 1 4 5 6 (by decide) (by decide) (by decide)
  have s18 := h.sector 0 4 5 1 2 6 3 (by decide)
  have s19 := h.sector 0 4 5 1 2 6 2 (by decide)
  have s20 := h.sector 2 4 1 0 5 6 3 (by decide)
  have s21 := h.sector 2 4 1 0 5 6 5 (by decide)
  have s22 := h.sector 2 5 4 0 1 6 3 (by decide)
  have s23 := h.sector 2 5 4 0 1 6 1 (by decide)
  have s24 := h.sector 2 6 5 4 0 1 0 (by decide)
  have s25 := h.sector 1 4 5 6 0 2 0 (by decide)
  have s26 := h.sector 1 4 5 6 0 2 3 (by decide)
  have s27 := h.sector 1 4 6 5 0 2 0 (by decide)
  have s28 := h.sector 1 4 6 5 0 2 3 (by decide)
  have s29 := h.sector 4 5 6 1 0 2 0 (by decide)
  have s30 := h.sector 5 6 4 2 0 1 0 (by decide)
  have s31 := h.sector 5 6 4 2 0 1 3 (by decide)
  have s32 := h.sector 6 5 4 2 0 1 0 (by decide)
  have s33 := h.sector 6 5 4 2 0 1 3 (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  grind (splits := 512)

private theorem order_cvuxsyz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 0 2 1 3 5 6 4) :
    InEitherTriangle (extendSigns σ) 5 3 6 4 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p3 := pack 0 2 4 5 (by decide) (by decide) (by decide)
  have p4 := pack 0 2 4 6 (by decide) (by decide) (by decide)
  have p5 := pack 0 2 3 4 (by decide) (by decide) (by decide)
  have p6 := pack 0 1 4 5 (by decide) (by decide) (by decide)
  have p7 := pack 0 1 4 6 (by decide) (by decide) (by decide)
  have p8 := pack 0 1 2 3 (by decide) (by decide) (by decide)
  have p9 := pack 0 1 2 5 (by decide) (by decide) (by decide)
  have p10 := pack 0 1 2 6 (by decide) (by decide) (by decide)
  have p11 := pack 0 1 3 4 (by decide) (by decide) (by decide)
  have p12 := pack 0 3 4 5 (by decide) (by decide) (by decide)
  have p13 := pack 0 3 4 6 (by decide) (by decide) (by decide)
  have p14 := pack 2 4 5 6 (by decide) (by decide) (by decide)
  have p15 := pack 2 3 4 6 (by decide) (by decide) (by decide)
  have p16 := pack 2 3 5 6 (by decide) (by decide) (by decide)
  have p17 := pack 1 4 5 6 (by decide) (by decide) (by decide)
  have p18 := pack 1 3 4 5 (by decide) (by decide) (by decide)
  have p19 := pack 1 3 4 6 (by decide) (by decide) (by decide)
  have p20 := pack 1 3 5 6 (by decide) (by decide) (by decide)
  have p21 := pack 3 4 5 6 (by decide) (by decide) (by decide)
  have s22 := h.sector 0 2 3 1 5 6 4 (by decide)
  have s23 := h.sector 0 2 3 1 5 6 5 (by decide)
  have s24 := h.sector 0 3 5 1 2 6 4 (by decide)
  have s25 := h.sector 0 3 5 1 2 6 2 (by decide)
  have s26 := h.sector 2 6 3 0 1 5 4 (by decide)
  have s27 := h.sector 2 6 3 0 1 5 1 (by decide)
  have s28 := h.sector 2 6 5 3 0 1 0 (by decide)
  have s29 := h.sector 1 0 2 3 5 6 4 (by decide)
  have s30 := h.sector 1 0 2 3 5 6 5 (by decide)
  have s31 := h.sector 1 3 5 6 0 2 0 (by decide)
  have s32 := h.sector 1 3 5 6 0 2 4 (by decide)
  have s33 := h.sector 1 3 6 5 0 2 0 (by decide)
  have s34 := h.sector 1 3 6 5 0 2 4 (by decide)
  have s35 := h.sector 3 0 2 6 1 5 4 (by decide)
  have s36 := h.sector 3 0 2 6 1 5 1 (by decide)
  have s37 := h.sector 3 2 6 5 0 1 0 (by decide)
  have s38 := h.sector 3 2 6 5 0 1 4 (by decide)
  have s39 := h.sector 3 5 6 1 0 2 0 (by decide)
  have s40 := h.sector 3 6 5 1 0 2 0 (by decide)
  have s41 := h.sector 5 1 0 3 2 6 4 (by decide)
  have s42 := h.sector 5 1 0 3 2 6 2 (by decide)
  have s43 := h.sector 5 6 3 2 0 1 0 (by decide)
  have s44 := h.sector 5 6 3 2 0 1 4 (by decide)
  have s45 := h.sector 6 5 3 2 0 1 0 (by decide)
  have s46 := h.sector 6 5 3 2 0 1 4 (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  grind (splits := 512)

private theorem order_cvuxysz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 0 2 1 3 4 6 5) :
    InEitherTriangle (extendSigns σ) 4 3 6 5 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p3 := pack 0 2 5 6 (by decide) (by decide) (by decide)
  have p4 := pack 0 1 5 6 (by decide) (by decide) (by decide)
  have p5 := pack 0 1 2 3 (by decide) (by decide) (by decide)
  have p6 := pack 0 1 2 4 (by decide) (by decide) (by decide)
  have p7 := pack 0 1 2 6 (by decide) (by decide) (by decide)
  have p8 := pack 2 3 5 6 (by decide) (by decide) (by decide)
  have p9 := pack 2 3 4 6 (by decide) (by decide) (by decide)
  have p10 := pack 2 4 5 6 (by decide) (by decide) (by decide)
  have p11 := pack 1 3 5 6 (by decide) (by decide) (by decide)
  have p12 := pack 1 3 4 6 (by decide) (by decide) (by decide)
  have p13 := pack 1 4 5 6 (by decide) (by decide) (by decide)
  have p14 := pack 3 4 5 6 (by decide) (by decide) (by decide)
  have s15 := h.sector 2 4 6 3 0 1 0 (by decide)
  have s16 := h.sector 2 6 4 3 0 1 0 (by decide)
  have s17 := h.sector 1 3 4 6 0 2 0 (by decide)
  have s18 := h.sector 1 3 4 6 0 2 5 (by decide)
  have s19 := h.sector 3 0 2 4 1 6 5 (by decide)
  have s20 := h.sector 3 0 2 4 1 6 1 (by decide)
  have s21 := h.sector 3 0 2 6 1 4 5 (by decide)
  have s22 := h.sector 3 0 2 6 1 4 1 (by decide)
  have s23 := h.sector 3 4 6 1 0 2 0 (by decide)
  have s24 := h.sector 3 6 4 1 0 2 0 (by decide)
  have s25 := h.sector 4 1 0 3 2 6 5 (by decide)
  have s26 := h.sector 4 1 0 3 2 6 2 (by decide)
  have s27 := h.sector 4 3 2 6 0 1 0 (by decide)
  have s28 := h.sector 4 3 2 6 0 1 5 (by decide)
  have s29 := h.sector 6 1 0 3 2 4 5 (by decide)
  have s30 := h.sector 6 1 0 3 2 4 2 (by decide)
  have s31 := h.sector 6 1 3 4 0 2 0 (by decide)
  have s32 := h.sector 6 1 3 4 0 2 5 (by decide)
  have s33 := h.sector 6 4 3 2 0 1 0 (by decide)
  have s34 := h.sector 6 4 3 2 0 1 5 (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  cases h₁ : σ 3 4 5 <;> cases h₂ : σ 3 4 6 <;> cases h₃ : σ 3 5 6 <;>
    cases h₄ : σ 4 5 6 <;> first
      | grind (splits := 512)
      | cases h₅ : σ 1 2 5 <;> cases h₆ : σ 0 3 5 <;> grind (splits := 512)

private theorem order_ucvsxyz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 1 0 2 4 5 6 3) :
    InEitherTriangle (extendSigns σ) 5 4 6 3 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p3 := pack 1 2 3 4 (by decide) (by decide) (by decide)
  have p4 := pack 1 2 3 5 (by decide) (by decide) (by decide)
  have p5 := pack 1 2 3 6 (by decide) (by decide) (by decide)
  have p6 := pack 3 4 5 6 (by decide) (by decide) (by decide)
  have p7 := pack 0 1 2 3 (by decide) (by decide) (by decide)
  have p8 := pack 0 1 2 4 (by decide) (by decide) (by decide)
  have p9 := pack 0 1 2 5 (by decide) (by decide) (by decide)
  have p10 := pack 0 1 2 6 (by decide) (by decide) (by decide)
  have p11 := pack 0 4 5 6 (by decide) (by decide) (by decide)
  have p12 := pack 2 3 5 6 (by decide) (by decide) (by decide)
  have p13 := pack 2 4 5 6 (by decide) (by decide) (by decide)
  have s14 := h.sector 1 4 5 2 0 6 3 (by decide)
  have s15 := h.sector 1 4 5 2 0 6 0 (by decide)
  have s16 := h.sector 0 6 5 4 1 2 1 (by decide)
  have s17 := h.sector 2 4 5 6 1 0 1 (by decide)
  have s18 := h.sector 2 4 5 6 1 0 3 (by decide)
  have s19 := h.sector 2 4 6 5 1 0 1 (by decide)
  have s20 := h.sector 2 4 6 5 1 0 3 (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  grind (splits := 512)

private theorem order_ucvxsyz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 1 0 2 3 5 6 4) :
    InEitherTriangle (extendSigns σ) 5 3 6 4 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p3 := pack 1 2 4 6 (by decide) (by decide) (by decide)
  have p4 := pack 1 2 3 4 (by decide) (by decide) (by decide)
  have p5 := pack 0 1 2 4 (by decide) (by decide) (by decide)
  have p6 := pack 0 1 2 3 (by decide) (by decide) (by decide)
  have p7 := pack 0 1 2 5 (by decide) (by decide) (by decide)
  have p8 := pack 0 1 2 6 (by decide) (by decide) (by decide)
  have p9 := pack 0 1 3 4 (by decide) (by decide) (by decide)
  have p10 := pack 0 3 4 6 (by decide) (by decide) (by decide)
  have p11 := pack 0 3 5 6 (by decide) (by decide) (by decide)
  have p12 := pack 2 4 5 6 (by decide) (by decide) (by decide)
  have p13 := pack 2 3 4 5 (by decide) (by decide) (by decide)
  have p14 := pack 2 3 4 6 (by decide) (by decide) (by decide)
  have p15 := pack 2 3 5 6 (by decide) (by decide) (by decide)
  have p16 := pack 3 4 5 6 (by decide) (by decide) (by decide)
  have s17 := h.sector 1 3 5 2 0 6 4 (by decide)
  have s18 := h.sector 1 3 5 2 0 6 0 (by decide)
  have s19 := h.sector 0 6 5 3 1 2 1 (by decide)
  have s20 := h.sector 2 1 0 3 5 6 4 (by decide)
  have s21 := h.sector 2 1 0 3 5 6 5 (by decide)
  have s22 := h.sector 2 3 5 6 1 0 1 (by decide)
  have s23 := h.sector 2 3 5 6 1 0 4 (by decide)
  have s24 := h.sector 2 3 6 5 1 0 1 (by decide)
  have s25 := h.sector 2 3 6 5 1 0 4 (by decide)
  have s26 := h.sector 3 1 0 6 2 5 4 (by decide)
  have s27 := h.sector 3 1 0 6 2 5 2 (by decide)
  have s28 := h.sector 3 0 6 5 1 2 1 (by decide)
  have s29 := h.sector 3 0 6 5 1 2 4 (by decide)
  have s30 := h.sector 3 6 5 2 1 0 1 (by decide)
  have s31 := h.sector 5 2 1 3 0 6 4 (by decide)
  have s32 := h.sector 5 2 1 3 0 6 0 (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  grind (splits := 512)

private theorem order_ucvxysz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 1 0 2 3 4 6 5) :
    InEitherTriangle (extendSigns σ) 4 3 6 5 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p3 := pack 1 2 5 6 (by decide) (by decide) (by decide)
  have p4 := pack 1 2 3 5 (by decide) (by decide) (by decide)
  have p5 := pack 1 2 4 5 (by decide) (by decide) (by decide)
  have p6 := pack 1 4 5 6 (by decide) (by decide) (by decide)
  have p7 := pack 0 1 5 6 (by decide) (by decide) (by decide)
  have p8 := pack 0 1 2 5 (by decide) (by decide) (by decide)
  have p9 := pack 0 1 2 3 (by decide) (by decide) (by decide)
  have p10 := pack 0 1 2 4 (by decide) (by decide) (by decide)
  have p11 := pack 0 1 2 6 (by decide) (by decide) (by decide)
  have p12 := pack 0 3 4 6 (by decide) (by decide) (by decide)
  have p13 := pack 2 3 5 6 (by decide) (by decide) (by decide)
  have p14 := pack 2 3 4 6 (by decide) (by decide) (by decide)
  have p15 := pack 2 4 5 6 (by decide) (by decide) (by decide)
  have s16 := h.sector 1 3 4 2 0 6 5 (by decide)
  have s17 := h.sector 1 3 4 2 0 6 0 (by decide)
  have s18 := h.sector 0 6 4 3 1 2 1 (by decide)
  have s19 := h.sector 2 3 4 6 1 0 1 (by decide)
  have s20 := h.sector 2 3 4 6 1 0 5 (by decide)
  have s21 := h.sector 4 3 0 6 1 2 1 (by decide)
  have s22 := h.sector 4 3 0 6 1 2 5 (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  cases h₁ : σ 3 4 5 <;> cases h₂ : σ 3 4 6 <;> cases h₃ : σ 3 5 6 <;>
    cases h₄ : σ 4 5 6 <;> first
      | grind (splits := 512)
      | cases h₅ : σ 1 2 5 <;> cases h₆ : σ 0 3 5 <;> grind (splits := 512)

private theorem order_uvcsxyz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 2 0 1 4 5 6 3) :
    InEitherTriangle (extendSigns σ) 5 4 6 3 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p0 := pack 0 1 2 4 (by decide) (by decide) (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  grind (splits := 512)

private theorem order_uvcxsyz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 2 0 1 3 5 6 4) :
    InEitherTriangle (extendSigns σ) 5 3 6 4 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p0 := pack 0 1 2 3 (by decide) (by decide) (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  grind (splits := 512)

private theorem order_uvcxysz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 2 0 1 3 4 6 5) :
    InEitherTriangle (extendSigns σ) 4 3 6 5 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p0 := pack 0 1 2 3 (by decide) (by decide) (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  grind (splits := 512)

private theorem order_vcusxyz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 1 2 0 4 5 6 3) :
    InEitherTriangle (extendSigns σ) 5 4 6 3 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p3 := pack 1 2 3 4 (by decide) (by decide) (by decide)
  have p4 := pack 1 2 3 6 (by decide) (by decide) (by decide)
  have p5 := pack 3 4 5 6 (by decide) (by decide) (by decide)
  have p6 := pack 2 3 4 5 (by decide) (by decide) (by decide)
  have p7 := pack 2 3 4 6 (by decide) (by decide) (by decide)
  have p8 := pack 2 3 5 6 (by decide) (by decide) (by decide)
  have p9 := pack 2 4 5 6 (by decide) (by decide) (by decide)
  have p10 := pack 0 1 2 3 (by decide) (by decide) (by decide)
  have p11 := pack 0 1 2 5 (by decide) (by decide) (by decide)
  have p12 := pack 0 1 2 6 (by decide) (by decide) (by decide)
  have p13 := pack 0 4 5 6 (by decide) (by decide) (by decide)
  have s14 := h.sector 2 5 4 1 0 6 3 (by decide)
  have s15 := h.sector 2 5 4 1 0 6 0 (by decide)
  have s16 := h.sector 4 5 6 0 1 2 1 (by decide)
  have s17 := h.sector 5 6 4 2 1 0 1 (by decide)
  have s18 := h.sector 5 6 4 2 1 0 3 (by decide)
  have s19 := h.sector 6 5 4 2 1 0 1 (by decide)
  have s20 := h.sector 6 5 4 2 1 0 3 (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  grind (splits := 512)

private theorem order_vcuxsyz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 1 2 0 3 5 6 4) :
    InEitherTriangle (extendSigns σ) 5 3 6 4 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p3 := pack 1 2 4 6 (by decide) (by decide) (by decide)
  have p4 := pack 1 2 3 4 (by decide) (by decide) (by decide)
  have p5 := pack 2 4 5 6 (by decide) (by decide) (by decide)
  have p6 := pack 2 3 4 5 (by decide) (by decide) (by decide)
  have p7 := pack 2 3 4 6 (by decide) (by decide) (by decide)
  have p8 := pack 2 3 5 6 (by decide) (by decide) (by decide)
  have p9 := pack 0 1 2 4 (by decide) (by decide) (by decide)
  have p10 := pack 0 1 2 5 (by decide) (by decide) (by decide)
  have p11 := pack 0 1 2 6 (by decide) (by decide) (by decide)
  have p12 := pack 0 3 5 6 (by decide) (by decide) (by decide)
  have p13 := pack 3 4 5 6 (by decide) (by decide) (by decide)
  have s14 := h.sector 2 5 3 1 0 6 4 (by decide)
  have s15 := h.sector 2 5 3 1 0 6 0 (by decide)
  have s16 := h.sector 3 5 6 0 1 2 1 (by decide)
  have s17 := h.sector 5 6 3 2 1 0 1 (by decide)
  have s18 := h.sector 5 6 3 2 1 0 4 (by decide)
  have s19 := h.sector 6 5 3 2 1 0 1 (by decide)
  have s20 := h.sector 6 5 3 2 1 0 4 (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  grind (splits := 512)

private theorem order_vcuxysz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 1 2 0 3 4 6 5) :
    InEitherTriangle (extendSigns σ) 4 3 6 5 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p3 := pack 1 2 5 6 (by decide) (by decide) (by decide)
  have p4 := pack 1 2 4 5 (by decide) (by decide) (by decide)
  have p5 := pack 1 4 5 6 (by decide) (by decide) (by decide)
  have p6 := pack 2 3 5 6 (by decide) (by decide) (by decide)
  have p7 := pack 2 3 4 6 (by decide) (by decide) (by decide)
  have p8 := pack 2 4 5 6 (by decide) (by decide) (by decide)
  have p9 := pack 0 1 5 6 (by decide) (by decide) (by decide)
  have p10 := pack 0 1 2 5 (by decide) (by decide) (by decide)
  have p11 := pack 0 1 2 3 (by decide) (by decide) (by decide)
  have p12 := pack 0 1 2 4 (by decide) (by decide) (by decide)
  have p13 := pack 0 1 2 6 (by decide) (by decide) (by decide)
  have p14 := pack 0 3 4 6 (by decide) (by decide) (by decide)
  have p15 := pack 3 4 5 6 (by decide) (by decide) (by decide)
  have s16 := h.sector 6 0 3 4 1 2 1 (by decide)
  have s17 := h.sector 6 0 3 4 1 2 5 (by decide)
  have s18 := h.sector 6 4 3 2 1 0 1 (by decide)
  have s19 := h.sector 6 4 3 2 1 0 5 (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  grind (splits := 512)

private theorem order_vucsxyz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 2 1 0 4 5 6 3) :
    InEitherTriangle (extendSigns σ) 5 4 6 3 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p0 := pack 0 1 2 4 (by decide) (by decide) (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  grind (splits := 512)

private theorem order_vucxsyz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 2 1 0 3 5 6 4) :
    InEitherTriangle (extendSigns σ) 5 3 6 4 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p0 := pack 0 1 2 3 (by decide) (by decide) (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  grind (splits := 512)

private theorem order_vucxysz (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    (h : TripleWedgeSigns (extendSigns σ) 2 1 0 3 4 6 5) :
    InEitherTriangle (extendSigns σ) 4 3 6 5 := by
  have w := h.wedge
  have t₁ := h.firstY
  have t₂ := h.firstZ
  have p0 := pack 0 1 2 3 (by decide) (by decide) (by decide)
  clear h pack
  simp (config := { decide := true }) only [InEitherTriangle, InTriangleCertificate,
    InsideFour, extendSigns, PacketAllowed, if_true, if_false] at *
  grind (splits := 512)

private theorem three_left_orders : ∀ c u v : Fin 7, c.val<3 → u.val<3 → v.val<3 →
    c≠u → c≠v → u≠v → ((c=0 ∧ u=1 ∧ v=2) ∨
      (c=0 ∧ u=2 ∧ v=1) ∨
      (c=1 ∧ u=0 ∧ v=2) ∨
      (c=2 ∧ u=0 ∧ v=1) ∨
      (c=1 ∧ u=2 ∧ v=0) ∨
      (c=2 ∧ u=1 ∧ v=0)) := by
  intro c u v
  fin_cases c <;> fin_cases u <;> fin_cases v <;> decide

private theorem four_right_orders : ∀ x y z s : Fin 7, 3≤x.val → 3≤s.val →
    x<y → y<z → s<z → s≠x → s≠y → ((x=4 ∧ y=5 ∧ z=6 ∧ s=3) ∨
      (x=3 ∧ y=5 ∧ z=6 ∧ s=4) ∨
      (x=3 ∧ y=4 ∧ z=6 ∧ s=5)) := by decide

/-- Claims 22.1–22.2: each of the six orders of the left vertices and
three possible positions of the earlier outsider forces the middle vertex
into the stated triangle. -/
theorem triple_wedge_triangle_signs (σ : SevenSigns) (pack : SortedPacketConstraints σ)
    {c u v x y z s : Fin 7} (h : TripleWedgeSigns (extendSigns σ) c u v x y z s)
    (lc : c.val<3) (lu : u.val<3) (lv : v.val<3) (cu : c≠u) (cv : c≠v) (uv : u≠v)
    (rx : 3≤x.val) (rs : 3≤s.val) (xy : x<y) (yz : y<z) (sz : s<z) (sx : s≠x) (sy : s≠y) :
    InEitherTriangle (extendSigns σ) y x z s := by
  have left := three_left_orders c u v lc lu lv cu cv uv
  have right := four_right_orders x y z s rx rs xy yz sz sx sy
  rcases left with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals rcases right with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  all_goals first
    | exact order_cuvsxyz σ pack h
    | exact order_cuvxsyz σ pack h
    | exact order_cuvxysz σ pack h
    | exact order_cvusxyz σ pack h
    | exact order_cvuxsyz σ pack h
    | exact order_cvuxysz σ pack h
    | exact order_ucvsxyz σ pack h
    | exact order_ucvxsyz σ pack h
    | exact order_ucvxysz σ pack h
    | exact order_uvcsxyz σ pack h
    | exact order_uvcxsyz σ pack h
    | exact order_uvcxysz σ pack h
    | exact order_vcusxyz σ pack h
    | exact order_vcuxsyz σ pack h
    | exact order_vcuxysz σ pack h
    | exact order_vucsxyz σ pack h
    | exact order_vucxsyz σ pack h
    | exact order_vucxysz σ pack h

end ConvexHoles
