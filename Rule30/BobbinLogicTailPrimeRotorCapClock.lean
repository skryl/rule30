import Rule30.BobbinLogicTailPrimeRotorProgram

/-!
The public clock for a closing patch. On a late answer the rays 68
and 67 inside the last untouched A field supply this exact clock.
The two-bit sequence has period 12 and uses no input-dependent bits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Rotor.Cap
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8500

def level (t j : Nat) : Bool :=
  ([0x3e28,0x2db,0xd25,0x33fb,0x1c04,0x241d,0x3c62,0x5ad,0x1a53,0x27bc,0x3847,0x9d8]
    : List Nat)[t%12]!.testBit (j%14)

def drive (t : Nat) : Nat := ([2,1,3,0,3,0,3,0,3,2,3,0] : List Nat)[t%12]!

variable {x : Tape} {n i t j : Nat}

theorem code (t : Nat) :
    (drive t).testBit 0=level (2+t) 68 ∧ (drive t).testBit 1=level (2+t) 67 := by
  have g : ∀r : Fin 12,(drive r.val).testBit 0=level (2+r.val) 68 ∧
      (drive r.val).testBit 1=level (2+r.val) 67 := by decide +kernel
  have v := g ⟨t%12,by omega⟩
  unfold drive level at v ⊢
  simp only [Nat.mod_mod,show (2+t%12)%12=(2+t)%12 by omega] at v
  exact v

private theorem step (t j : Nat) :
    level (t+1) (j+2)=(level t (j+2) ^^ (level t (j+1) || level t j)) := by
  have g : ∀r : Fin 12,∀k : Fin 14,level (r.val+1) (k.val+2)=
      (level r.val (k.val+2) ^^ (level r.val (k.val+1) || level r.val k.val)) :=
    by decide +kernel
  have h := g ⟨t%12,by omega⟩ ⟨j%14,by omega⟩
  unfold level at h ⊢
  simp only [Nat.mod_mod,show (t%12+1)%12=(t+1)%12 by omega,
    show (j%14+2)%14=(j+2)%14 by omega,show (j%14+1)%14=(j+1)%14 by omega] at h
  exact h

theorem early (d : drop x n=stock) (l : 2*t≤j) : steps x t (n+j)=level t j := by
  induction t generalizing j with
  | zero => exact congrFun d j
  | succ t ih =>
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 2≤j by omega)
    rw [show j=k+2 by omega,←Nat.add_assoc,steps,push,
      Nat.add_assoc n k 2,Nat.add_assoc n k 1,ih (by omega),ih (by omega),ih (by omega),step]

private theorem piece (h : Distance x n 1) (d : drop x n=stock) (l : t<12) :
    steps x t (n+68)=level t 68 ∧ steps x t (n+67)=level t 67 := by
  let u := ((stack 1).reverse.take t).reverse
  have p : Future x n (u.reverse++(stack 1).reverse.drop t) := by
    rw [show u.reverse=((stack 1).reverse.take t) by unfold u;rw [List.reverse_reverse],
        List.take_append_drop]
    exact h.future
  have f := (Live.split p).1
  have g : u.length=t := by
    rw [show u=((stack 1).reverse.take t).reverse from rfl,List.length_reverse,
      List.length_take,List.length_reverse,stack,train_size,Nat.min_eq_left (by omega)]
  rw [Fifteen.At,g] at f
  have k : ∀r : Fin 12,let z := fillTrace (((stack 1).reverse.take r.val).reverse) stock
                       z 68=level r.val 68 ∧ z 67=level r.val 67 := by decide +kernel
  have v : drop (steps x t) n=fillTrace u stock := by rw [Repeat.before,f,d]
  exact ⟨(congrFun v 68).trans (k ⟨t,l⟩).1,(congrFun v 67).trans (k ⟨t,l⟩).2⟩

theorem after (h : Distance x n i) (d : drop x n=stock) (l : t≤12*i) :
    steps x t (n+68)=level t 68 ∧ steps x t (n+67)=level t 67 := by
  by_cases e : t=12*i
  · subst t
    have g := h.stock d wind
    have f (j : Nat) : level (12*i) j=stock j := by
      unfold level
      rw [show (12*i)%12=0 by omega];rfl
    rw [f,f]
    exact ⟨congrFun g 68,congrFun g 67⟩
  obtain ⟨a,r⟩ := Nat.exists_eq_add_of_le (show t/12+(1:Nat)≤i by omega)
  rw [r,Nat.add_assoc] at h
  have g := piece (t:=t%12) h.split.2.split.1 (h.split.1.stock d wind) (by omega)
  rw [←steps_add,show 12*(t/12)+t%12=t by omega] at g
  unfold level at g ⊢
  simp only [Nat.mod_mod] at g
  exact g

end Field.Pair.Prime.Rotor.Cap
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
