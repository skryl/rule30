import Rule30.PentaTollSwiftBootSolo

/-! The two output lamps on every turn read the same site-220
datum. All finite tests use the actual finite precursor of the
fixed receiver, including its first pickup at time zero. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo
open Rule30.HiddenTile
open Attach (East)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

def seen (x : Row) (n : Nat) := run x (69537*n) 220
def emit (x : Row) (n : Nat) := run x (69537*n+349) (-1)
def Attached (x : Row) (d n : Nat) := ∀j,j<n → seen x (d+j)=emit x j

namespace Profile

def raw (p : Profile) (b : Bool) (w : List Bool) := p.rig.row (b::w)
def trial (p : Profile) (m : Nat) (b : Bool) (w : List Bool) : Row := fun i =>
  if i < -↑(344+69537*m:Nat) then false
  else if i< -59 then Ring.west (p.prepare m) (i+59)
  else Loop.row b w i

theorem agrees (p : Profile) (m : Nat) (b : Bool) (w : List Bool)
    (i : Int) (l : -↑(344+69537*m:Nat)≤i) :
    p.trial m b w i=p.raw b w i := by
  rw [trial,if_neg (by omega),raw,p.installed,Attach.encode,Attach.row]
  split
  · exact (Loop.westPins (p.pins m) (i+59) (by omega) (by omega)).symm
  rfl

theorem finite (p : Profile) (m : Nat) (b : Bool) (w : List Bool) (j : Nat) (l : j≤m) :
    seen (p.trial m b w) j=seen (p.raw b w) j :=
  cone (p.agrees m b w) _ _ (by omega)

theorem start (p : Profile) (b : Bool) (w : List Bool) : seen (p.raw b w) 0=b := by
  rw [raw,p.installed,Attach.encode]
  exact Attach.read p.tape b w

theorem isolated (p : Profile) (w : List Bool) (i : Int) : p.raw false w i≠p.raw true w i ↔ i=220 := by
  rw [raw,raw,p.installed,p.installed,Attach.encode,Attach.encode,Attach.row,Attach.row]
  split
  · simp;omega
  exact Loop.isolated w i

theorem western (p : Profile) (b c : Bool) (w v : List Bool) (n m : Nat) (i : Int) (l : i<220) :
    run (p.raw b w) (69537*n) i=run (p.raw c v) (69537*m) i := by
  rw [raw,raw,p.installed,p.installed]
  exact p.closed.repeat _ _ n m i l

theorem eastern (p : Profile) (b : Bool) (w : List Bool) (j : Nat) :
    seen (p.raw b w) j=Attach.iterate p.tape 69537 (Attach.input b w) j 0 := by
  rw [raw,p.installed]
  exact p.closed.sample _ j 0

theorem tapping (p : Profile) (u : East) :
    let x := Attach.board p.tape false u
    run x 349 (-1)=u 0 ∧ run x 352 (-1)=u 0 ∧
      run x 344 4=u 0 ∧ run x 344 5=false := by
  have h := EyeLatch.read (q:=false) (b:=u 0) (warm p.tape false u)
  exact ⟨(p.burst u).1,(p.burst u).2.1,h.1,h.2.1⟩

theorem signals (p : Profile) (b : Bool) (w : List Bool) (j : Nat) :
    let x := p.raw b w
    emit x j=seen x j ∧ run x (69537*j+352) (-1)=seen x j ∧
      run x (69537*j+344) 4=seen x j ∧ run x (69537*j+344) 5=false := by
  dsimp only
  rw [p.eastern,raw,p.installed,emit,run_add _ (69537*j) 349,run_add _ (69537*j) 352,run_add _ (69537*j) 344,p.closed.orbit]
  exact p.tapping (Attach.iterate p.tape 69537 (Attach.input b w) j)

def Check (p : Profile) (b : Bool) (w : List Bool) (d n : Nat) :=
  let y := p.trial (d+n-1) b w
  ∀j,j<n → seen y (d+j)=seen y j

theorem check_iff (p : Profile) (b : Bool) (w : List Bool) (d n : Nat) (l : 0<d) :
    p.Check b w d n ↔ Attached (p.raw b w) d n := by
  constructor <;> intro h j u <;> have v := h j u
  · rw [p.finite _ _ _ _ (by omega),p.finite _ _ _ _ (by omega)] at v
    exact v.trans (p.signals b w j).1.symm
  rw [p.finite _ _ _ _ (by omega),p.finite _ _ _ _ (by omega)]
  exact v.trans (p.signals b w j).1


end Profile

abbrev raw := standard.raw
abbrev trial := standard.trial

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo
