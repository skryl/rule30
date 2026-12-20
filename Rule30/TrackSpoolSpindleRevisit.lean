import Rule30.TrackSpoolSpindleCause

/-!
A reusable X letter on the same moving rays. A 14-site periodic
background on its east provides the 12-tick clock. There is no
condition on any western site.
-/
namespace Rule30.TrackSpool.Spindle.Revisit
open Ruler (frame)
open HiddenTile (tick Strip)
set_option maxHeartbeats 5000000
set_option maxRecDepth 4500

def tone (t : Nat) := (0x660d99 >>> (2*(t%12)))%4
def wall : Nat → Nat
  | 0 => 0x304d
  | t+1 => tick (wall t+2^14*(wall t%4))%2^14
def cell (t i : Nat) := (wall (t%12)).testBit (i%14)
def east (j r : Int) := cell 0 (r-(j+23)).toNat
def Clock (x : Row) (j : Int) := ∀t,Strip (frame x t) (j+23) 2 (tone t)
def layer (s : Nat) : Nat → Nat
  | 0 => s
  | t+1 => tick (2^23*tone t+layer s t)%2^23

theorem checked :
    (∀t : Fin 12,∀i : Fin 14,cell (t.val+1) i.val=
      localRule (cell t.val i.val) (cell t.val (i.val+1)) (cell t.val (i.val+2))) ∧
    (∀t : Fin 12,∀i : Fin 2,cell t.val i.val=(tone t.val).testBit i.val) := by
  decide +kernel

variable {x y : Row} {j : Int} {t s : Nat}

theorem field (h : ∀r,j+23≤r → x r=east j r) (t i : Nat) :
    frame x t (j+23+↑i)=cell t i := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,h _ (by omega),east,show (j+23+↑i-(j+23)).toNat=i by omega]
  | succ t ih =>
    rw [HiddenTile.advance,show j+23+↑i+1=j+23+↑(i+1) by omega,
      show j+23+↑i+2=j+23+↑(i+2) by omega,ih,ih,ih]
    have e := checked.1 ⟨t%12,by omega⟩ ⟨i%14,by omega⟩
    simp only [cell,Nat.mod_mod,show (t%12+1)%12=(t+1)%12 by omega,
      show (i%14+1)%14=(i+1)%14 by omega,show (i%14+2)%14=(i+2)%14 by omega] at e
    exact e.symm

theorem active (h : ∀r,j+23≤r → x r=east j r) : Clock x j := by
  intro t i l
  have q := checked.2 ⟨t%12,by omega⟩ ⟨i,l⟩
  simp only [cell,tone,Nat.mod_mod] at q
  rw [field h]
  exact q

theorem Clock.same (g : Clock x j) (h : ∀r,j+23≤r → x r=y r) : Clock y j := by
  intro t i l
  rw [←Ruler.same h _ _ (by omega)]
  exact g t i l

theorem Clock.later (g : Clock x j) (l : t%12=0) : Clock (frame x t) j := by
  intro r
  rw [←Ruler.add,show tone r=tone (t+r) by unfold tone;rw [show (t+r)%12=r%12 by omega]]
  exact g _

theorem Clock.run (g : Clock x j) (z : Strip x j 23 s) (l : s<2^23) (t : Nat) :
    Strip (frame x t) j 23 (layer s t) := by
  induction t with
  | zero => rw [Ruler.origin,layer];exact z
  | succ t ih =>
    have u : Strip (frame x t) (j+23-↑(23:Nat)) 23 (layer s t) := by
      rw [show j+23-↑(23:Nat)=j by omega]
      exact ih
    have f : layer s t<2^23 := by
      cases t
      · exact l
      exact Nat.mod_lt _ (by decide)
    have r := HiddenTile.Pace.join u (g t) f
    rw [show j+23-↑(23:Nat)=j by omega] at r
    exact r.next.trim (by decide) rfl

end Rule30.TrackSpool.Spindle.Revisit
