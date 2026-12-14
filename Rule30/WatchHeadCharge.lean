import Rule30.WatchHeadDirect

/-!
Transfer a raw cell to the high register, run the three-cycle and
restore the bit to the edge. No other initial cell is constrained.
-/
namespace Rule30.Watched.Control.Motion.Head.Gap

open Vault

def code := Ray.loader 6 ++ (Duet.packet .cycle ++ expose false)

theorem size : width code=229 ∧ time code=566 := by
  have a := Duet.packets .cycle
  change (width (Duet.packet .cycle),time (Duet.packet .cycle))=(132,380) at a
  rw [Prod.mk.injEq] at a
  rw [code,(plus _ _).1,(plus _ _).2,(plus _ _).1,(plus _ _).2,
    Ray.loader_size.1,Ray.loader_size.2,a.1,a.2,(expose_size false).1,(expose_size false).2]
  decide

theorem correct (x : Nat) : legal code x=true ∧ (result code x).testBit 0=x.testBit 0 := by
  obtain ⟨a,c⟩ := Ray.loaded x
  obtain ⟨u,d⟩ := Duet.correct c .cycle
  obtain ⟨l,r⟩ := exposed d false
  obtain ⟨_,_,_,h₁,h₂⟩ := join (Ray.loader 6)
    (Duet.packet .cycle ++ expose false) (fun _ => false) x
  obtain ⟨_,_,_,e₁,e₂⟩ := join (Duet.packet .cycle) (expose false) (fun _ => false)
      (result (Ray.loader 6) x)
  rw [code,h₁,h₂,e₁,e₂,a,u,l,r,Bool.false_xor]
  cases x.testBit 0 <;> exact ⟨rfl,rfl⟩

def charge : Block where
  steps := 566
  span := 229
  route := compile code
  update := result code
  good _ := True
  pace := by decide
  extend h := by rw [←size.1];exact Loop.extend h _
  done := by
    intro x _ p
    rw [←size.1,←size.2]
    exact depart (correct x).1 p

theorem returned (p : Rail) (x : Nat) :
    let z := build (charge.route p) x
    let a := frame z 180 97
    let c := frame z 560 229
    let w := frame z 566 229
    a 4=true ∧ a 36=(!z 1) ∧ c 4=(!a 36) ∧ w 1=c 4 := by
  obtain ⟨h,k⟩ := Ray.loaded x
  obtain ⟨u,v⟩ := Duet.correct k .cycle
  have d : frame (build (charge.route p) x) 180 97=
      source (Duet.packet .cycle++expose false) p (result (Ray.loader 6) x) := by
    rw [←Ray.loader_size.1,←Ray.loader_size.2]
    exact through h _ _
  have s : frame (build (charge.route p) x) 560 229=
      source (expose false) p (result (Duet.packet .cycle) (result (Ray.loader 6) x)) := by
    have f : width (Duet.packet .cycle)=132 ∧ time (Duet.packet .cycle)=380 := by
      have q := Duet.packets .cycle;rw [Prod.mk.injEq] at q;exact q
    rw [show 560=180+380 by decide,show 229=97+132 by decide,←Vault.frames,d,←f.1,←f.2]
    exact through u _ _
  have e : frame (build (charge.route p) x) 566 229=build p (result code x) :=
    by rw [←size.1,←size.2];exact depart (correct x).1 p
  dsimp only
  rw [d,s,e,source,source,Control.edge,Control.edge,(correct x).2,
      (Duet.entry k _).1,(Duet.entry k _).2,(Duet.entry v _).1]
  cases x.testBit 0 <;> decide

end Rule30.Watched.Control.Motion.Head.Gap
