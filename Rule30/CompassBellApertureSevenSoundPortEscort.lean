import Rule30.CompassBellApertureSevenSoundPortEscortLimit

/-!
The same-address obstruction for a moving reader is stronger
than a collision of traces. An arbitrary moving half-space,
starting at installation and extending forever, reappears in
the same phase. This includes the entire finite history of
any fixed collection of stationary windows before receipt.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
open Rotor.Front.Pair.Compass
open Tide (address pivot spot crest)
open Queue.Fast (Clock)
open Pulse (Word)
open Ruler (frame)

def Again (c : Clock) (a : Int) (d : Nat) :=
  ∀ (t : Nat) (z : Int),a+↑t≤z →
    run c.x (c.P*d+t) (z+↑(c.P*d:Nat))=run c.x t z

theorem again (c : Clock) (a : Int) (B : Nat) :
    ∃d>B,d%13=0 ∧ Again c a d := by
  let k := (c.tap 0-a).toNat+1
  have b : c.tap k<a := by
    have u := Tide.level c 0 k
    rw [Nat.zero_add] at u
    unfold k at *
    omega
  let l := 13*(B+1)
  let d := 2^k*l
  have h : ∀z≥a,frame c.x (c.P*d) z=c.x z := by
    intro z g
    have f := c.periodic 0 k l z (by omega)
    rw [Nat.zero_add,c.zero] at f
    exact f
  refine ⟨d,?_,?_,?_⟩
  · have := Nat.le_mul_of_pos_left l (Nat.two_pow_pos k)
    unfold d l at *
    omega
  · rw [show d=13*(2^k*(B+1)) by unfold d l;rw [Nat.mul_left_comm],Nat.mul_mod_right]
  intro t z u
  have f := Ruler.same h t (z-↑t) (by omega)
  rwa [←Ruler.add,frame,frame,Int.sub_add_cancel,
    show z-↑t+↑(c.P*d+t:Nat)=z+↑(c.P*d:Nat) by omega] at f

variable {c : Clock} {n d i : Nat}

theorem Again.copy {a : Int} (h : Again c a d) (l : a≤endRay c i-3) (n : Nat) :
    ∀z≥endRay c i-3,c.row (n+d) z=c.row n z := by
  intro z b
  rw [Clock.row,Clock.row,frame,frame,Nat.mul_add,Nat.add_comm (c.P*n),
    show z+↑(c.P*d+c.P*n:Nat)=z+↑(c.P*n:Nat)+↑(c.P*d:Nat) by omega]
  exact h _ _ (by omega)

theorem displaced (u : ∀z≥endRay c i-3,c.row (n+d) z=c.row n z)
    (v : c.E+n=stamp i) (f : Equipped c i) :
    Tagged c i (n+d) ∧ Sounded c i (n+d) ∧ Ring (run c.x (c.P*(n+d))) (spot c i (n+d)) := by
  have s := span c i
  have g := spaceFor c i
  have a := f.fixed.live v
  have r := raw.mp a.2
  have x : Strip (c.row n) (pivot c i) := by
    refine ⟨?_,?_⟩
    · exact r.1.1
    intro k l
    rw [Clock.row,frame,show pivot c i-16-↑k+↑(c.P*n:Nat)=spot c i n-16-↑k by unfold spot;omega]
    exact a.1.lower k l
  have b := (placed (y:=c.row (n+d)) r x (by omega) (fun z l=>u z (by omega))).1
  refine ⟨fun z l=>(u z (by omega)).trans (tag v z l),raw.mpr b,?_⟩
  have t (k : Nat) (l : k≤3) :
      run (c.row (n+d)) (duration c i+k) (pivot c i-57)=
      run (c.row n) (duration c i+k) (pivot c i-57) := by
    have w := Ruler.same u (duration c i+k) (pivot c i-57-↑(duration c i+k:Nat)) (by omega)
    rwa [frame,frame,Int.sub_add_cancel] at w
  have e : Decision (c.row (n+d)) (pivot c i) (duration c i+1) true := by
    refine ⟨b.1,⟨by omega,?_,?_⟩,?_⟩
    · rw [Lost,t 1 (by decide),(f.first v).1];simp
    · intro j l g
      exact g (b.2 j (by omega))
    rw [Lost,show duration c i+1+2=duration c i+3 by omega,t 3 (by decide),(f.first v).2]
    simp
  exact e.physical.read.mpr rfl

namespace Source

theorem sameRay {p : Plan.Target} {w : Word} (g : installed p w c) (f : Equipped c i)
    (v : c.E+n=stamp i) (a : Int) (B : Nat) :
    ∃d>B,d%13=0 ∧ Again c a d ∧ FalseReport c (Tide.Source.rules p w) i (n+d) := by
  obtain ⟨d,l,e,h⟩ := again c (min a (endRay c i-3)) B
  obtain ⟨z,y,t⟩ := displaced (h.copy (by omega) n) v f
  refine ⟨d,l,e,fun s j u=>h s j (by omega),z,y,t,?_⟩
  intro k b
  obtain ⟨r,u⟩ := b.age g.loaded g.starts
  have a' := (Queue.Flare.Focus.Path.reaches r).2
  rw [←g.starts,←u] at a'
  have q := (f.fixed.exactRead z).mp y
  obtain ⟨a₁,a₂⟩ := (c.parsed a' ..).mp q
  rw [←a₁,←a₂] at a'
  unfold stamp at v
  omega

end Source
end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
