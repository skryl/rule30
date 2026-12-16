import Rule30.BobbinGuardBand

/-! Every virtual command lies on the ordinary moving row at the
usual age multiplied by the common factor 2^k of the restart. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program Config initial next halted)
open Queue.Fast (Clock shape raw)
open Queue.Binary (State Move Loaded age parse capacity elapsed)
open Queue.Flare.Focus (cfg)
open Queue.Flare.Focus.Path (state live successor)
set_option Elab.async false

def Located (c : Clock) {p : Program} (s : Config p) (k n : Nat) :=
  s.phase=Queue.phase p (3*k) ∧ c.E+n=age k s.tape ∧
    s.tape.length≤capacity c (raw p).length k

variable {c : Clock} {p : Program} {s : Config p} {k n m i j : Nat} {w v : Word}

theorem jump (t : Loaded c p) (u : Located c s k n)
    (g : Move c (shape p) (c.row n) m) : Located c (next s) (k+1) (n+m) := by
  have a : State c s n := ⟨_,u⟩
  have r := (Queue.Binary.transition c t a).1.mp ⟨_,g⟩
  obtain ⟨b,w,z⟩ : ∃ b w,s=cfg p (3*k) (b::w) := by
    obtain ⟨f,_⟩ := u
    cases s with
    | mk b w =>
      cases w with
      | nil => exact (r rfl).elim
      | cons a w => exact ⟨_,_,by rw [cfg,←f]⟩
  rw [z] at u ⊢
  obtain ⟨_,e,l⟩ := u
  change c.E+n=age k (b::w) at e
  rw [(Queue.Binary.rawMove c t e l _).mp g,Queue.Flare.Focus.step,Located,
      show 3*(k+1)=3*k+3 by omega,←Nat.add_assoc,e,(Queue.Binary.crossed ..).2]
  exact ⟨rfl,rfl,Queue.Binary.step p k b w l⟩

theorem origin (a : Insert c p w j k n v) (h : k%p.size=0) :
    Located c (initial p v) k n := by
  refine ⟨?_,a.2.2⟩
  apply Fin.ext
  simp [initial,Queue.phase,h]

theorem track (t : Loaded c p) (a : Located c (initial p v) k n)
    (g : Walk c p n i m) : Located c (state p v i) (k+i) m := by
  induction i generalizing m with
  | zero =>
    rw [Walk] at g
    subst m
    exact a
  | succ i ih =>
    obtain ⟨z,d,w,b,rfl⟩ := g
    rw [successor,←Nat.add_assoc]
    exact jump t (ih w) b

theorem scaled (t : Loaded c p) (a : Located c (initial p v) k n) :
    Walk c p n i m ↔ live p v i ∧ c.E+m=2^k*age i (state p v i).tape := by
  have u : State c (initial p v) n := ⟨_,a⟩
  have r (z : Nat) (h : Walk c p n i z) :
      c.E+z=2^k*age i (state p v i).tape := by
    rw [(track t a h).2.1,age,age,Nat.pow_add,Nat.mul_assoc]
  constructor
  · exact fun h => ⟨(recorded t u h).1,r _ h⟩
  rintro ⟨l,e⟩
  obtain ⟨z,h⟩ := (extend t u).mpr l
  rw [show m=z from Nat.add_left_cancel (e.trans (r z h).symm)]
  exact h

theorem command (t : Loaded c p) (a : Located c (initial p v) k n)
    (g : Walk c p n i m) :
    ∀ r u,parse c (raw p).length (c.row m) r u=true ↔
      k+i=r ∧ u=(state p v i).tape :=
  Queue.Binary.parsed c (track t a g).2.1 (track t a g).2.2

end Rule30.ForwardLoom.Bobbin.Guard
