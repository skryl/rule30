import Rule30.Quad.GliderThresholdCuts

/-! No occurrence precedes the true signal while the final idle
card is traversed. -/
namespace Rule30.Quad.Glider.Threshold
open Ruler Packet

def At (x : Row) (t : Nat) (j : Int) (d n : Nat) :=
  Has (frame x (t+d)) j n (lane d n).raw

variable {x : Row} {t s d e n m : Nat} {j : Int}

theorem At.more (a : At x t j d n) (h : Table.Reach (lane d n) (lane e m))
    (l : d≤e) : At x t j e m := by
  have z := (h a).2
  rw [←add,show t+d+((lane e m).tick-(lane d n).tick)=t+e by simp only [lane,Tally.spot];omega] at z
  exact z

theorem At.excludes (a : At x t j d n) (site : j+↑t+1956= -54)
    (z : rejects n (lane d n).raw (1956-d) (e-d)=true)
    (g : d≤1956) (l : t+d≤s) (r : s<t+e) : ¬signal x s :=
  cone a (by omega) z l (by omega)

theorem overlap (e : signal x t) (l : s<t) (r : t≤s+3) : ¬signal x s := by
  intro f
  have d : t=s+1 ∨ t=s+2 ∨ t=s+3 := by omega
  rcases d with a|a|a
  · have g := f ⟨2,by decide⟩
    have u := e ⟨1,by decide⟩
    dsimp only at g u
    rw [a,show s+1+1=s+2 by omega, g] at u
    contradiction
  · have g := f ⟨2,by decide⟩
    have u := e ⟨0,by decide⟩
    dsimp only at g u
    rw [a,g] at u
    contradiction
  have g := f ⟨4,by decide⟩
  have u := e ⟨1,by decide⟩
  dsimp only at g u
  rw [a,show s+3+1=s+4 by omega,g] at u
  contradiction

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private theorem check0 : rejects 2562 (lane 0 2562).raw (1956-0) (112-0)=true := by
  decide +kernel

private theorem check112 : rejects 2410 (lane 112 2410).raw (1956-112) (650-112)=true := by
  decide +kernel

private theorem check650 : rejects 1709 (lane 650 1709).raw (1956-650) (890-650)=true := by
  decide +kernel

private theorem check890 : rejects 1394 (lane 890 1394).raw (1956-890) (1081-890)=true := by
  decide +kernel

private theorem check1081 : rejects 1147 (lane 1081 1147).raw (1956-1081) (1337-1081)=true := by
  decide +kernel

private theorem check1337 : rejects 815 (lane 1337 815).raw (1956-1337) (1520-1337)=true := by
  decide +kernel

private theorem check1520 : rejects 580 (lane 1520 580).raw (1956-1520) (1645-1520)=true := by
  decide +kernel

private theorem check1645 : rejects 418 (lane 1645 418).raw (1956-1645) (1730-1645)=true := by
  decide +kernel

private theorem check1730 : rejects 308 (lane 1730 308).raw (1956-1730) (1800-1730)=true := by
  decide +kernel

private theorem check1800 : rejects 216 (lane 1800 216).raw (1956-1800) (1842-1800)=true := by
  decide +kernel

private theorem check1842 : rejects 161 (lane 1842 161).raw (1956-1842) (1874-1842)=true := by
  decide +kernel

private theorem check1874 : rejects 122 (lane 1874 122).raw (1956-1874) (1892-1874)=true := by
  decide +kernel

private theorem check1892 : rejects 97 (lane 1892 97).raw (1956-1892) (1911-1892)=true := by
  decide +kernel

private theorem check1911 : rejects 70 (lane 1911 70).raw (1956-1911) (1921-1911)=true := by
  decide +kernel

private theorem check1921 : rejects 55 (lane 1921 55).raw (1956-1921) (1929-1921)=true := by
  decide +kernel

theorem finalCard (a : At x t j 0 2562) (site : j+↑t+1956= -54)
    (b : signal x (t+1932)) (l : t≤s) (r : s<t+1932) : ¬signal x s := by
  have h0 := a
  by_cases z112 : s<t+112
  · exact h0.excludes (e:=112) site check0 (by decide) (by omega) z112
  have h112 := h0.more (e:=112) (m:=2410) Tally.start2Pass (by decide)
  by_cases z650 : s<t+650
  · exact h112.excludes (e:=650) site check112 (by decide) (by omega) z650
  have h650 := h112.more (e:=650) (m:=1709) Tally.first2Pass (by decide)
  by_cases z890 : s<t+890
  · exact h650.excludes (e:=890) site check650 (by decide) (by omega) z890
  have h890 := h650.more (e:=890) (m:=1394) Tally.middle2Pass (by decide)
  by_cases z1081 : s<t+1081
  · exact h890.excludes (e:=1081) site check890 (by decide) (by omega) z1081
  have h1081 := h890.more (e:=1081) (m:=1147) Tally.write2Pass (by decide)
  by_cases z1337 : s<t+1337
  · exact h1081.excludes (e:=1337) site check1081 (by decide) (by omega) z1337
  have h1337 := h1081.more (e:=1337) (m:=815) lane1337 (by decide)
  by_cases z1520 : s<t+1520
  · exact h1337.excludes (e:=1520) site check1337 (by decide) (by omega) z1520
  have h1520 := h1337.more (e:=1520) (m:=580) lane1520 (by decide)
  by_cases z1645 : s<t+1645
  · exact h1520.excludes (e:=1645) site check1520 (by decide) (by omega) z1645
  have h1645 := h1520.more (e:=1645) (m:=418) lane1645 (by decide)
  by_cases z1730 : s<t+1730
  · exact h1645.excludes (e:=1730) site check1645 (by decide) (by omega) z1730
  have h1730 := h1645.more (e:=1730) (m:=308) lane1730 (by decide)
  by_cases z1800 : s<t+1800
  · exact h1730.excludes (e:=1800) site check1730 (by decide) (by omega) z1800
  have h1800 := h1730.more (e:=1800) (m:=216) lane1800 (by decide)
  by_cases z1842 : s<t+1842
  · exact h1800.excludes (e:=1842) site check1800 (by decide) (by omega) z1842
  have h1842 := h1800.more (e:=1842) (m:=161) lane1842 (by decide)
  by_cases z1874 : s<t+1874
  · exact h1842.excludes (e:=1874) site check1842 (by decide) (by omega) z1874
  have h1874 := h1842.more (e:=1874) (m:=122) lane1874 (by decide)
  by_cases z1892 : s<t+1892
  · exact h1874.excludes (e:=1892) site check1874 (by decide) (by omega) z1892
  have h1892 := h1874.more (e:=1892) (m:=97) lane1892 (by decide)
  by_cases z1911 : s<t+1911
  · exact h1892.excludes (e:=1911) site check1892 (by decide) (by omega) z1911
  have h1911 := h1892.more (e:=1911) (m:=70) lane1911 (by decide)
  by_cases z1921 : s<t+1921
  · exact h1911.excludes (e:=1921) site check1911 (by decide) (by omega) z1921
  have h1921 := h1911.more (e:=1921) (m:=55) lane1921 (by decide)
  by_cases z1929 : s<t+1929
  · exact h1921.excludes (e:=1929) site check1921 (by decide) (by omega) z1929
  exact overlap b r (by omega)

end Rule30.Quad.Glider.Threshold
