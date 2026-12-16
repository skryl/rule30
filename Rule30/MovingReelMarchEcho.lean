import Rule30.MovingReelMarchFifoSeed

/-!
March instructions with an arbitrary western continuation. This
allows a right-moving read followed by more March instructions.
-/
namespace Rule30.MovingReel.March.Echo
open Drive (Command)
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open Pulse (prev)

def pair (c : Command) (p : Row) : Nat → Nat × Nat
  | 0 => (c.left,c.low)
  | i+1 =>
    let v := pair c p i
    (prev 26 (p (site i+13)) v.1 v.2,v.1)

def field (c : Command) (p : Row) (j : Int) :=
  if -13≤j then c.arm.testBit (j+13).toNat else (pair c p (-14-j).toNat).1.testBit 0

def cell (c : Command) (p : Row) (i t : Nat) :=
  if t<26 then (pair c p i).1.testBit t else p (site i+13)

def West (z p : Row) := ∀j<0,z j=p j

def route (cs : List Command) (p : Row) := cs.foldr field p

def Agree (x y : Row) (k : Nat) := ∀j,-(k:Int)≤j → j<0 → x j=y j

variable {p z : Row} {c : Command} {t : Nat}

theorem header (h : West z (field c p)) : word z (-13) 13=c.arm%8192 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 8192=2^13 by decide,Nat.testBit_mod_two_pow]
  by_cases l : i<13
  · rw [Center.word_bit _ _ l,h _ (by omega),field,
      if_pos (by omega),show (-13+(i:Int)+13).toNat=i by omega,
      decide_eq_true l,Bool.true_and]
  rw [←Nat.mod_eq_of_lt (Center.Reverse.short ..),Nat.testBit_mod_two_pow,
    decide_eq_false l,Bool.false_and,Bool.false_and]

theorem back (c : Command) (p : Row) (i : Nat) :
    pair c p (i+1)=(prev 26 (p (site i+13)) (pair c p i).1
      (pair c p i).2,(pair c p i).1) := by rw [pair]

theorem extend {x y : Row} {k : Nat} (a : Agree x y k) (c : Command) :
    Agree (field c x) (field c y) (k+13) := by
  have eq (i : Nat) (l : i≤k) : pair c x i=pair c y i := by
    induction i with
    | zero => rw [pair,pair]
    | succ i ih =>
      rw [back,back,ih (by omega),a (site i+13) (by unfold site;omega) (by unfold site;omega)]
  intro j l _
  rw [field,field]
  split
  · rfl
  rw [eq _ (by omega)]

theorem through {x y : Row} {k : Nat} (a : Agree x y k) (cs : List Command) :
    Agree (route cs x) (route cs y) (k+13*cs.length) := by
  induction cs with
  | nil => simpa [route] using a
  | cons c cs ih =>
    rw [List.length_cons,show k+13*(cs.length+1)=k+13*cs.length+13 by omega]
    exact extend ih c

theorem past (c : Command) (p : Row) (i : Nat) (h : t<26) :
    cell c p (i+1) t=((cell c p i t || (pair c p i).2.testBit t) ^^ cell c p i (t+1)) := by
  have f : (((pair c p i).1 >>> 1) % 2^25 |||
        (if p (site i+13) then 2^25 else 0)).testBit t=cell c p i (t+1) := by
    rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Sieve.cap,cell,Nat.add_comm 1]
    by_cases l : t+1<26
    · rw [if_pos l,decide_eq_true (by omega : t<25),
        decide_eq_false (by omega : ¬25=t)];simp
    rw [if_neg l,decide_eq_false (by omega : ¬t<25),decide_eq_true (by omega : 25=t)];simp
  rw [cell,if_pos h,back]
  dsimp only
  rw [prev,Nat.testBit_xor,show 26-1=25 by decide,f,Nat.testBit_or]
  simp only [cell,if_pos h]

theorem pass (h : West z (field c p)) (P : Row → Nat → Prop)
    (initial : word z (-13) 13=c.arm%8192 → P z 0)
    (advance : ∀{x t},t<26 → P x t → x (-14)=c.left.testBit t →
      (c.left.testBit t=true ∨ x (-13)=c.low.testBit t) ∧ P (step x) (t+1)) :
    West (view (run z 26) (-13)) p ∧
      ∀t≤26,P (run z t) t ∧ (t<26 → run z t (-14)=c.left.testBit t) := by
  have along (t : Nat) (l : t≤26) :
      (∀i,run z t (site i)=cell c p i t) ∧ P (run z t) t := by
    induction t with
    | zero =>
      refine ⟨fun i=>?_,initial (header h)⟩
      rw [run,h _ (by unfold site;omega),field,
        if_neg (by unfold site;omega),show (-14-site i).toNat=i by unfold site;omega,
        cell,if_pos (by decide)]
    | succ t ih =>
      obtain ⟨left,r⟩ := ih (by omega)
      have d : t<26 := by omega
      have g := advance d r (by
        rw [←show site 0= -14 by decide,left,cell,if_pos d,pair])
      refine ⟨?_,g.2⟩
      intro i
      have f : (cell c p i t || run z t (site i+1))=
          (cell c p i t || (pair c p i).2.testBit t) := by
        cases i with
        | zero =>
          rw [cell,if_pos d,pair,show site 0+1= -13 by decide]
          rcases g.1 with m|m
          · dsimp only;rw [m,Bool.true_or,Bool.true_or]
          rw [m]
        | succ i =>
          rw [show site (i+1)+1=site i by unfold site;omega,left,back]
          dsimp only
          rw [cell,cell,if_pos d,if_pos d,back]
      rw [run,step,show site i-1=site (i+1) by unfold site;omega,left,left,
        localRule,f,past c p i d]
      exact (by decide : ∀a b : Bool,(a ^^ b ^^ a)=b) _ _
  constructor
  · intro j l
    have g := (along _ (Nat.le_refl 26)).1 (-1-j).toNat
    rw [cell,if_neg (by omega),show site (-1-j).toNat= -13+j by unfold site;omega,
      show (-13:Int)+j+13=j by omega] at g
    exact g
  intro t l
  refine ⟨(along t l).2,fun d=>?_⟩
  rw [←show site 0= -14 by decide,(along t l).1,cell,if_pos d,pair]

end Rule30.MovingReel.March.Echo
