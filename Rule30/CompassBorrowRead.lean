import Rule30.CompassBorrowCarry

/-!
At each decision read the same moving rays for B. The current
two-bit source A chooses the calibration of these readings. The
decoder reconstructs any requested signed residue without using
the starting rank or the elapsed number of cycles.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Borrow
open Ruler
open Arithmetic (Tape)
open Duplex (residue)

theorem memory.good (s : State) : Good (memory s.a s.b) s := by
  have h := page.good (rank s)
  rwa [locate.exact] at h

theorem ray.zero : ray 0=22 := by
  have e := (memory.jump 0 0 0).2
  have lo := far 0
  have a : memory 0 0 22=false := (memory.good ⟨0,0⟩).1.initial.2.2.2.2
  have b : memory 0 (0+↑(2^0:Nat)) 22=true := (memory.good ⟨0,1⟩).1.initial.2.2.2.2
  by_cases w : ray 0<22
  · rw [e _ w,a] at b
    exact False.elim (Bool.false_ne_true b)
  omega

theorem ray.one : ray 1=21 := by
  have g := memory.jump 0 0 1
  have lo := far 1
  have a : second (memory 0 0)=false := (memory.good ⟨0,0⟩).2
  have b : second (memory 0 (0+↑(2^1:Nat)))=true := (memory.good ⟨0,2⟩).2
  by_cases w : ray 1<21
  · have h : second (memory 0 (0+↑(2^1:Nat)))=second (memory 0 0) := by
      rw [second,second,(front g 23).2 _ w]
    rw [h,a] at b
    exact False.elim (Bool.false_ne_true b)
  omega

abbrev Delay := Nat → Nat
def sample (d : Delay) (x : Row) : Tape := fun i => frame x (d i) (ray i)
def bit (d : Delay) (a : Fin 4) (b : Int) := sample d (memory a b)

theorem bit.flip (d : Delay) (a : Fin 4) (b : Int) (i : Nat) :
    bit d a (b+↑(2^i:Nat)) i=(!bit d a b i) := by
  have h := (front (memory.jump a b i) (d i)).1
  exact (show ∀ u v : Bool, u≠v → u=(!v) by decide) _ _ h

theorem bit.repeat (d : Delay) (a : Fin 4) (b : Int) (i : Nat) :
    bit d a (b+↑(2^(i+1):Nat)) i=bit d a b i := by
  rw [Nat.pow_succ,Nat.mul_two,Int.natCast_add,← Int.add_assoc,bit.flip,bit.flip,Bool.not_not]

theorem bit.reduced (d : Delay) (a : Fin 4) (b : Int) (i : Nat) :
    bit d a b i=bit d a (residue b (i+1)) i := by
  let p := (↑(2^(i+1):Nat):Int)
  have same (v : Int) (n : Nat) : bit d a (v+p*n) i=bit d a v i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (↑(n+1:Nat):Int)=↑n+1 by omega,Int.mul_add,Int.mul_one,← Int.add_assoc,
        bit.repeat,ih]
  have h := Int.emod_add_ediv b p
  rw [Duplex.residue.rank]
  obtain ⟨n,t|t⟩ : ∃ n : Nat, b/p=↑n ∨ b/p= -↑n := ⟨_,Int.natAbs_eq _⟩
  · rw [t] at h
    exact (congrArg (fun z => bit d a z i) h.symm).trans (same (b%p) n)
  rw [t,Int.mul_neg] at h
  have e : b+p*n=b%p := by omega
  exact (same b n).symm.trans (congrArg (fun z => bit d a z i) e)

def decode (d : Delay) (a : Fin 4) (r : Tape) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let b := decode d a r i
    if bit d a b i=r i then b else b+2^i

theorem decode.exact (d : Delay) (a : Fin 4) (b : Int) (w : Nat) :
    decode d a (bit d a b) w=residue b w := by
  induction w with
  | zero => simp [decode,residue]
  | succ i ih =>
    rw [decode,ih]
    have e := bit.reduced d a b i
    rcases Duplex.residue.step b i with t|t
    · rw [t] at e
      rw [if_pos e.symm,t]
    rw [t,Int.natCast_add,bit.flip] at e
    rw [if_neg (by rw [e];simp),t]

theorem recovered (s : State) (n w : Nat) (d : Delay) :
    let v := iterateSource next s n
    decode d v.a (sample d (visit s n)) w=residue v.b w := by
  dsimp only
  have e : visit s n=memory (iterateSource next s n).a (iterateSource next s n).b := by
    rw [visit.page,memory,trajectory]
    exact congrArg page (locate.rank _).symm
  rw [e]
  exact decode.exact ..

theorem serial (s : State) (n i : Nat) :
    sample index (visit s n) i=
      run (install s) (64*n+index i) (position s+↑(64*n:Nat)+22) := by
  rw [sample,visit.at,ray]
  congr 1
  omega

theorem serial.order (i : Nat) : index i<index (i+1) := by
  have h := grows i
  unfold ray at h
  omega

theorem conditional (s : State) (n w : Nat) (d : Delay) :
    let x := visit s n
    let v := iterateSource next s n
    let y := frame x 64
    let flag := frame x 47 24
    decode d v.a (sample d x) w=residue v.b w ∧
      decode d (down v.a) (sample d y) w=residue (v.b-flag.toNat) w := by
  refine ⟨recovered ..,?_⟩
  have g := recovered (next s) n w d
  have e : visit (next s) n=frame (visit s n) 64 := by
    rw [visit.page,visit.page,page.next,rank.next]
    rw [show rank s+1+n=rank s+↑n+1 by omega]
  have u : iterateSource next (next s) n=next (iterateSource next s n) := by
    rw [trajectory,trajectory,locate.next,rank.next]
    rw [show rank s+1+n=rank s+↑n+1 by omega]
  dsimp only at g
  rw [e,u,(command s n).2.1] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Borrow
