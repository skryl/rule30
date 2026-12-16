import Rule30.TrackChimeFrostFlightCause

/-! After a broken flight the first fresh admitted packet to reach
the same moving ray passes it. No timing comparison or delay counter
appears in the definition of this next packet. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

def reaches (x : Row) (n j : Nat) :=
  travels x n (7+j/2) ∧ (j%2=1 → right x n (8+j/2)=true)

def fails (x : Row) (n j : Nat) := reaches x n j ∧ echo x n j 8=false

def passes (x : Row) (n j : Nat) := reaches x n j ∧ echo x n j 8=true

def Reply (x : Row) (allow : Nat → Bool) (j n u : Nat) :=
  fails x n j ∧ n<u ∧ allow u=true ∧ passes x u j ∧
    ∀m,n<m → m<u → allow m=true → ¬reaches x m j

variable (p : CTS.Program) (w : Word) [layout : Layout p w]

theorem present (n j : Nat) (g : Slate.start p w n=true) :
    reaches (row p w) n j ↔ on p w n j=true := by
  have r := readings (row p w) n (j/2)
  rw [reaches,flight _ _ _ _ g,r.2,powered,powered]
  constructor
  · rintro ⟨⟨_,a⟩,b⟩
    refine ⟨g,fun k l => ?_⟩
    by_cases h : k<2*(j/2)
    · exact a _ h
    rw [show k=2*(j/2) by omega]
    exact b (by omega)
  rintro ⟨_,a⟩
  exact ⟨⟨g,fun k l => a _ (by omega)⟩,fun h => a _ (by omega)⟩

theorem stop (n j : Nat) (g : Slate.start p w n=true) :
    fails (row p w) n j ↔ out p w j n=true := by
  rw [fails,present _ _ _ _ g,out,Bool.and_eq_true]
  refine and_congr_right fun h => ?_
  rw [samples _ _ _ _ _ h (by decide),decide_eq_true rfl,Bool.true_xor,Bool.not_eq_false']
  rfl

theorem go (n j : Nat) (g : Slate.start p w n=true) :
    passes (row p w) n j ↔ on p w n (j+1)=true := by
  rw [passes,present _ _ _ _ g,on,Bool.and_eq_true]
  refine and_congr_right fun h => ?_
  rw [samples _ _ _ _ _ h (by decide),decide_eq_true rfl,Bool.true_xor]
  rfl

theorem visits (r m : Nat) (g : Slate.start p w m=true) (l : 0<m)
    (v : reaches (row p w) m (addr p w r)) : 2^(origin p w+r) ∣ m := by
  obtain ⟨k,b,e,a⟩ := split _ _ _ g l
  have x := (runTo _ _ _ _ _ e a _).mp ((present _ _ _ _ g).mp v)
  have y : r≤k := by
    by_cases h : k<r
    · have z := strict (board p w) (origin p w) k r h
      unfold addr at x
      omega
    omega
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.add_le_add_left y _)) ⟨b,e⟩

theorem reply (r n b : Nat) (e : n=2^(origin p w+r)*b) (g : b%2=1) :
    Reply (row p w) (Slate.start p w) (addr p w r) n (n+2^(origin p w+r)) := by
  have x := launched _ _ _ _ _ e
  have l := Nat.two_pow_pos (origin p w+r)
  obtain ⟨k,c,z,h⟩ := Sieve.valuation ((b+1)/2) (by omega)
  have u : n+2^(origin p w+r)=2^(origin p w+(r+1+k))*c := by
    rw [e,←Nat.mul_succ,show b.succ=2*(2^k*c) by omega,←Nat.add_assoc,←Nat.add_assoc,
      Nat.pow_add (n:=k),Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc]
  have a := launched _ _ _ _ _ u
  refine ⟨(stop _ _ _ _ x).mpr ((fired _ _ _ _).mpr ⟨r,b,rfl,e,g⟩),by omega,
    a,(go _ _ _ _ a).mpr ((runTo _ _ _ _ _ u h _).mpr ?_),?_⟩
  · exact strict (board p w) (origin p w) r (r+1+k) (by omega)
  intro m p0 p1 y s
  obtain ⟨v,j⟩ := visits _ _ _ _ y (by omega) s
  have u : b<v := Nat.lt_of_mul_lt_mul_left (by rw [←e,←j];exact p0)
  have f := Nat.mul_le_mul_left (2^(origin p w+r)) u
  rw [Nat.mul_succ,←e,←j] at f
  omega

end Rule30.TrackChime.Frost.Flight
