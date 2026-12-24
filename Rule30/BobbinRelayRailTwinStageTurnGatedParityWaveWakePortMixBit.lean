import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixWalk

/-!
One arbitrary-width register bit and the physical debit bit suffice at a fixed downstream site.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def bit (x : Row) (o : Int) (T n N r : Nat) (c : Bool) (d t : Nat)
    (w : Tape) (b : Bool) :=
  rail (input x o T n N r w b c) (origin N) (Nor.prime (date N r) (period n)+t)
    (↑(address x o T n)+↑d)

def Which (d : Nat) := d=3 ∨ d=7 ∨ d=12

def sensitivity (x : Row) (o : Int) (T n N r : Nat) (c : Bool)
    (d t : Nat) (w : Tape) :=
  bit x o T n N r c d t w false ^^ bit x o T n N r c d t w true

variable {x : Row} {o : Int} {T n N : Nat}

theorem pin (h : Drifted x o T) (l : 1≤N) (q : 1≤n) (r : Nat) (c : Bool) :
    ∃d,Which d ∧ Often (fun t => Mixed (fun u v =>
      bit x o T n N r c d t (data x o T n N r u) (branch x o T n N r u v))) := by
  rcases outputs h l q r c with e|e|e
  · exact ⟨3,Or.inl rfl,e⟩
  · exact ⟨7,Or.inr (Or.inl rfl),e⟩
  exact ⟨12,Or.inr (Or.inr rfl),e⟩

theorem same {a b : Tape} (w : ∀i<n,a i=b i)
    (x : Row) (o : Int) (T N r : Nat) (c : Bool) (d t : Nat) :
    sensitivity x o T n N r c d t a=sensitivity x o T n N r c d t b := by
  have e : visit x o T n N r a=visit x o T n N r b := by
    simp only [visit,indexEq w]
  unfold sensitivity bit input layout
  rw [e]

theorem edge (h : Drifted x o T) (l : 1≤N) (q : 1≤n) (r : Nat) (c : Bool) :
    ∃d,Which d ∧ ∃i<n,∃a b,
      Write.Opposite b a n i ∧ Often (fun t =>
        sensitivity x o T n N r c d t a≠sensitivity x o T n N r c d t b) := by
  obtain ⟨d,u,w⟩ := pin h l q r c
  let f := sensitivity x o T n N r c d
  let a := data x o T n N r false
  let b := data x o T n N r true
  have y : Often (fun t => f t a≠f t (vary a b n)) := by
    intro s
    obtain ⟨t,k,g⟩ := w s
    refine ⟨t,k,?_⟩
    have e : f t (vary a b n)=f t b := same (fun i m => if_pos m) _ _ _ _ _ _ _ _
    change f t a≠f t (vary a b n)
    rw [e]
    simp only [Mixed,branch,reorder] at g
    exact g
  obtain ⟨i,v,z⟩ := path f a b n y
  obtain ⟨t,_,e⟩ := z 0
  exact ⟨d,u,i,v,_,_,changed e,z⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
