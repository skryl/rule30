import Rule30.MovingReelMarchEdit

/-!
The program may be finite or infinite. Each western column uses
only a finite prefix of it. On an end symbol the remaining field
is one fixed phase of the Flare wall.
-/
namespace Rule30.MovingReel.March.Drive
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Pulse (prev)

structure Command where
  left : Nat
  arm : Nat
  low : Nat
  deriving Repr, DecidableEq

abbrev Program := Nat → Option Command
def skip (p : Program) (k : Nat) : Program := fun i=>p (k+i)
def defined (p : Program) (k : Nat) := ∀i<k,p i≠none
def finite (w : List Command) : Program := fun i=>w[i]?
def Infinite (p : Program) := ∀i,p i≠none
def Period (p : Program) (n d : Nat) := 0<d ∧ skip p (n+d)=skip p n
def rest (p : Program) : Program := fun i=>p (i+1)
def ctrl (p : Program) := (p 0).getD ⟨0,0,0⟩
def stop (j : Int) := bit (252+j)

def pair (p : Program) : Nat → Nat × Nat
  | 0 => ((ctrl p).left,(ctrl p).low)
  | i+1 =>
    let v := pair p i
    let last := if rest p 0=none then stop (site i+13)
                else if i<13 then (ctrl (rest p)).arm.testBit (12-i)
                else (pair (rest p) (i-13)).1.testBit 0
    (prev 26 last v.1 v.2,v.1)
termination_by i=>i

def field (p : Program) (j : Int) :=
  if p 0=none then stop j
  else if -13≤j then (ctrl p).arm.testBit (j+13).toNat
  else (pair p (-14-j).toNat).1.testBit 0

def cell (p : Program) (i t : Nat) :=
  if t<26 then (pair p i).1.testBit t else field (rest p) (site i+13)

def West (z : Row) (p : Program) := ∀j<0,z j=field p j

def boot (p : Program) (z : Row) : Row := fun j=>if j<0 then field p j else z j

variable {p : Program} {z : Row} {c : Command} {t : Nat}

theorem enough (w : List Command) : defined (finite w) w.length := by
  intro i h
  rw [finite,List.getElem?_eq_getElem h];simp

theorem loaded (p : Program) (z : Row) : West (boot p z) p :=
  fun j l=>by rw [boot,if_pos l]

theorem startData (p : Program) (z : Row) (n : Nat) : word (boot p z) 0 n=word z 0 n := by
  apply Center.words_equal
  intro i _
  rw [boot,if_neg (by omega)]

theorem chain (p : Program) (k : Nat) : rest (skip p k)=skip p (k+1) := by
  funext j
  rw [rest,skip,skip,show k+(j+1)=k+1+j by omega]

theorem current (e : p 0=some c) : ctrl p=c := by rw [ctrl,e];rfl

theorem header (e : p 0=some c) (h : West z p) : word z (-13) 13=c.arm%8192 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 8192=2^13 by decide,Nat.testBit_mod_two_pow]
  by_cases l : i<13
  · rw [Center.word_bit _ _ l,h _ (by omega),field,e,if_neg (by simp),
      if_pos (by omega),current e,show (-13+(i:Int)+13).toNat=i by omega,
      decide_eq_true l,Bool.true_and]
  rw [←Nat.mod_eq_of_lt (Center.Reverse.short ..),Nat.testBit_mod_two_pow,
    decide_eq_false l,Bool.false_and,Bool.false_and]

theorem back (p : Program) (i : Nat) :
    pair p (i+1)=(prev 26 (field (rest p) (site i+13)) (pair p i).1 (pair p i).2,(pair p i).1) := by
  rw [pair,field]
  by_cases f : rest p 0=none
  · simp only [if_pos f]
  rw [if_neg f,if_neg f]
  by_cases h : i<13
  · rw [if_pos h,if_pos (by unfold site;omega),
      show (site i+13+13).toNat=12-i by unfold site;omega]
  rw [if_neg h,if_neg (by unfold site;omega),
    show (-14-(site i+13)).toNat=i-13 by unfold site;omega]

theorem past (i : Nat) (h : t<26) :
    cell p (i+1) t=((cell p i t || (pair p i).2.testBit t) ^^ cell p i (t+1)) := by
  have f : (((pair p i).1 >>> 1) % 2^25 |||
        (if field (rest p) (site i+13) then 2^25 else 0)).testBit t=cell p i (t+1) := by
    rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Sieve.cap,cell,Nat.add_comm 1]
    by_cases l : t+1<26
    · rw [if_pos l,decide_eq_true (by omega : t<25),
        decide_eq_false (by omega : ¬25=t)];simp
    rw [if_neg l,decide_eq_false (by omega : ¬t<25),decide_eq_true (by omega : 25=t)];simp
  rw [cell,if_pos h,back]
  dsimp only
  rw [prev,Nat.testBit_xor,show 26-1=25 by decide,f,Nat.testBit_or]
  simp only [cell,if_pos h]

theorem pass (e : p 0=some c) (h : West z p) (P : Row → Nat → Prop)
    (initial : word z (-13) 13=c.arm%8192 → P z 0)
    (advance : ∀{x t},t<26 → P x t → x (-14)=c.left.testBit t →
      (c.left.testBit t=true ∨ x (-13)=c.low.testBit t) ∧ P (step x) (t+1)) :
    West (view (run z 26) (-13)) (rest p) ∧
      ∀t≤26,P (run z t) t ∧ (t<26 → run z t (-14)=c.left.testBit t) := by
  have along (t : Nat) (l : t≤26) :
      (∀i,run z t (site i)=cell p i t) ∧ P (run z t) t := by
    induction t with
    | zero =>
      refine ⟨fun i=>?_,initial (header e h)⟩
      rw [run,h _ (by unfold site;omega),field,e,if_neg (by simp),
        if_neg (by unfold site;omega),show (-14-site i).toNat=i by unfold site;omega,
        cell,if_pos (by decide)]
    | succ t ih =>
      obtain ⟨left,r⟩ := ih (by omega)
      have d : t<26 := by omega
      have g := advance d r (by
        rw [←show site 0= -14 by decide,left,cell,if_pos d,pair,current e])
      refine ⟨?_,g.2⟩
      intro i
      have f : (cell p i t || run z t (site i+1))=
          (cell p i t || (pair p i).2.testBit t) := by
        cases i with
        | zero =>
          rw [cell,if_pos d,pair,current e,show site 0+1= -13 by decide]
          rcases g.1 with m|m
          · dsimp only;rw [m,Bool.true_or,Bool.true_or]
          rw [m]
        | succ i =>
          rw [show site (i+1)+1=site i by unfold site;omega,left,back]
          dsimp only
          rw [cell,cell,if_pos d,if_pos d,back]
      rw [run,step,show site i-1=site (i+1) by unfold site;omega,left,left,
        localRule,f,past i d]
      exact (by decide : ∀a b : Bool,(a ^^ b ^^ a)=b) _ _
  constructor
  · intro j l
    have g := (along _ (Nat.le_refl 26)).1 (-1-j).toNat
    rw [cell,if_neg (by omega),show site (-1-j).toNat= -13+j by unfold site;omega,
      show (-13:Int)+j+13=j by omega] at g
    exact g
  intro t l
  refine ⟨(along t l).2,fun d=>?_⟩
  rw [←show site 0= -14 by decide,(along t l).1,cell,if_pos d,pair,current e]

end Rule30.MovingReel.March.Drive
