import Rule30.QuickLibrarySignal

/-!
One fixed pair of periodic tails suffices for every length. The initial
rail at the latch has a single independently set data bit. Both outcomes
have the same terminal word to time a pair of fixed detectors.
-/
namespace Rule30.Quick.Seven.Library.Carrier
open Decade (Rail Schedule packed rewind pairs pull)
open FiniteDriver (Machine)
open Jump (saved)

def alt (j : Nat) := decide (j%2=0)
def Stable (r : Rail) (a : Nat) := ∀ j, r (j+a)=alt j

theorem Stable.pulled {r : Rail} {a : Nat} (h : Stable r a) (p : Decade.Pair) :
    Stable (pull r p) (a+6) := by
  have e (j : Nat) : pairs r p (j+a)=pairs alt (pairs r p a) j := by
    induction j with
    | zero => rw [Nat.zero_add];rfl
    | succ j ih => rw [Nat.succ_add,pairs,ih,h];rfl
  have q (j : Nat) : pairs r p (j+(a+6))=(alt j,alt (j+1)) := by
    induction j with
    | zero =>
      rw [Nat.zero_add,Nat.add_comm a 6,e]
      exact (show ∀ b c : Bool, pairs alt (b,c) 6=(alt 0,alt 1)
        by decide +kernel) (pairs r p a).1 (pairs r p a).2
    | succ j ih =>
      rw [Nat.succ_add,pairs,ih,show j+(a+6)=j+6+a by omega,h]
      simp only [Decade.push,localRule,alt,show (j+6)%2=j%2 by omega,
        show (j+1+1)%2=j%2 by omega]
      by_cases b : j%2=0
      · simp [b,show (j+1)%2≠0 by omega]
      simp [b,show (j+1)%2=0 by omega]
  exact fun j => congrArg Prod.fst (q j)

theorem Stable.rewound {r : Rail} {a : Nat} (h : Stable r a) (f : Schedule) (t d : Nat) :
    Stable (rewind r f t d) (a+6*d) := by
  induction d generalizing t with
  | zero => exact h
  | succ d ih =>
    rw [rewind,Nat.mul_succ,← Nat.add_assoc]
    exact (ih _).pulled _

theorem Stable.pushed {r : Rail} {a : Nat} (h : Stable r a) (b : Bool) :
    Stable ((rest b).run r) (a+475) := by
  have d : Stable (insert.run r) (a+7) := by
    intro j
    rw [insert,Machine.delay_ok,if_neg (by omega),show j+(a+7)-7=j+a by omega]
    exact h j
  simp only [rest,Machine.combine,write,second,Wire.of,Mixer.scan]
  exact (d.rewound (writeCmd b) 0 39).rewound secondCmd 0 39

theorem stable (n : Nat) : Stable (supply n) (361+547*n) := by
  induction n with
  | zero =>
    intro j
    simp only [supply,terminal,if_neg (show ¬j+(361+547*0)≤360 by omega),alt]
    exact decide_eq_decide.mpr (by omega)
  | succ n ih =>
    rw [supply,command,Machine.combine,first,Wire.of,Mixer.scan,
      show 361+547*(n+1)=361+547*n+475+6*12 by omega]
    exact (ih.pushed true).rewound firstCmd 0 12

def reach (n : Nat) := 361+547*n+475

def head (k : Bool) := if k then 0x2fecfa else 0x2facfa
def word (k : Bool) (x : Nat) := head k ||| (x <<< 27)

theorem start (k : Bool) (x : Nat) : Fits (word k x) (middle false k) := by
  have e := (show ∀ k : Bool, 0<(middle false k).count ∧
      head k=(middle false k).get 0 ∧ (middle false k).width=27 by decide +kernel) k
  refine ⟨⟨0,e.1⟩,?_⟩
  change word k x%2^(middle false k).width=(middle false k).get 0
  rw [e.2.2,←e.2.1]
  have a : head k<2^27 := by cases k <;> decide
  rw [← Nat.mod_eq_of_lt a]
  apply Twenty.equal_mod
  intro i l
  simp only [word,Nat.testBit_or,Nat.testBit_shiftLeft,
    show ¬27≤i by omega,decide_false,Bool.false_and,Bool.or_false]


theorem high (n : Nat) (k : Bool) (x j : Nat) :
    raw n (word k x) (28+↑j)=x.testBit j := by
  have a : head k<2^27 := by cases k <;> decide
  rw [raw,show (28:Int)+↑j=1+↑(27+j:Nat) by omega,Decade.east,
    word,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 27≤27+j)))]
  simp [show 27+j-27=j by omega]

def launchBit (n : Nat) (k : Bool) (x : Nat) := station (n+1) (raw n (word k x))

theorem oneBit (n : Nat) (k : Bool) (x : Nat) (i : Int) :
    launchBit n k x i=if i=7*↑n+22 then k else launchBit n false x i := by
  let j := -7*↑(n+1:Nat)+i
  have l : i=7*↑n+22 ↔ j=15 := by unfold j;omega
  simp only [launchBit,station,here,l]
  by_cases a : j≤0
  · simp only [raw,packed,if_pos (show -7*↑(n+1:Nat)+i≤0 from a),
      if_neg (show j≠15 by omega)]
  by_cases b : 28≤j
  · obtain ⟨u,e⟩ : ∃ u : Nat, j=28+↑u := ⟨(j-28).toNat,by omega⟩
    rw [if_neg (show j≠15 by omega),show -7*↑(n+1:Nat)+i=28+↑u from e,high,high]
  obtain ⟨u,e⟩ : ∃ u : Nat, j=1+↑u := ⟨(j-1).toNat,by omega⟩
  have d : u<27 := by omega
  have g : (head k).testBit u=if (1:Int)+↑u=15 then k else (head false).testBit u :=
    (show ∀ k : Bool,∀ j : Fin 27,
      (head k).testBit j.val=if (1:Int)+↑j.val=15 then k else (head false).testBit j.val
      by decide +kernel) k ⟨u,d⟩
  simp only [show -7*↑(n+1:Nat)+i=1+↑u from e,e,raw,Decade.east,word,
    Nat.testBit_or,Nat.testBit_shiftLeft,show ¬27≤u by omega,decide_false,
    Bool.false_and,Bool.or_false]
  exact g

namespace Alarm

def left : Period := ⟨[true,false],by decide⟩
def right : Period := ⟨[false],by decide⟩

private theorem read (i : Nat) : left.read i=alt i := by
  simp only [left,Period.read,List.get_eq_getElem,show [true,false].length=2 by rfl,alt]
  by_cases h : i%2=0
  · simp [h]
  simp [show i%2=1 by omega]

def size (n : Nat) (w : List Bool) := reach n+28+w.tail.length
def source (n : Nat) (w : List Bool) := raw n (word (w.head?.getD false) (saved w.tail))

def home (n : Nat) : Encoding where
  left := left
  right := right
  start _ := origin (reach n)
  data w := List.ofFn fun i : Fin (size n w) => source n w (origin (reach n)+↑i.val)

theorem row (n : Nat) (k : Bool) (w : List Bool) :
    (home n).row (k::w)=raw n (word k (saved w)) := by
  have e (j : Nat) : left.read j=((rest true).run (supply n)) (j+reach n) := by
    rw [read];exact ((stable n).pushed true j).symm
  funext i
  rw [Encoding.row]
  by_cases lo : i<origin (reach n)
  · rw [if_pos (show i<(home n).start (k::w) from lo)]
    let j := (origin (reach n)-i-1).toNat
    have a : (home n).left.read ((home n).start (k::w)-i-1).toNat =
        ((rest true).run (supply n)) (j+reach n) := e _
    rw [a,raw,show i= -↑(j+reach n) by unfold j;unfold origin at *;omega,Decade.west]
  rw [if_neg (show ¬i<(home n).start (k::w) from lo)]
  have len : ((home n).data (k::w)).length=reach n+28+w.length := List.length_ofFn
  have s : (home n).start (k::w)=origin (reach n) := rfl
  dsimp only
  split
  · simp only [home,List.get_eq_getElem,List.getElem_ofFn]
    rw [show origin (reach n)+↑(i-origin (reach n)).toNat=i by omega]
    rfl
  next h =>
    rw [len,s] at h
    let j := (i-28).toNat
    have t : w.length+1≤j := by unfold j;unfold origin at h;omega
    rw [show i=28+↑j by unfold j;unfold origin at h;omega,high,
      saved,(Watched.terminated _).2 j t]
    exact (show ∀ j, right.read j=false by intro y;simp [right,Period.read]) _

def bits (n : Nat) (k : Bool) (w : List Bool) := List.replicate n true ++ false::k::w

def parse : List Bool → Nat × List Bool
  | [] => (0,[])
  | false::w => (0,w)
  | true::w => ((parse w).1+1,(parse w).2)

theorem decode (n : Nat) (k : Bool) (w : List Bool) : parse (bits n k w)=(n,k::w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show bits (n+1) k w=true::bits n k w by
      simp only [bits,List.replicate_succ,List.cons_append],parse,ih]

def code : Encoding where
  left := left
  right := right
  start w := let u := parse w; (locate (u.1+1) (home u.1)).start u.2
  data w := let u := parse w; (home u.1).data u.2

theorem encoded (n : Nat) (k : Bool) (w : List Bool) :
    code.row (bits n k w)=launchBit n k (saved w) := by
  have s : code.start (bits n k w)=(locate (n+1) (home n)).start (k::w) := by
    simp only [code,decode]
  have d : code.data (bits n k w)=(locate (n+1) (home n)).data (k::w) := by
    simp only [code,decode,locate]
  rw [launchBit,←row,←relocate]
  funext i
  rw [Encoding.row,Encoding.row,s,d]
  rfl

theorem detector (n : Nat) (k b : Bool) (w : List Bool) (t : Nat) :
    (marker b).fires (run (code.row (bits n k w)) t) ↔ t=endTime n ∧ flip (n+1) k=b := by
  rw [encoded]
  exact firstHit (start k _) b t

theorem unbounded (m : Nat) (b : Bool) :
    ∃ n t, m<t ∧ ∀ (v : Bool) (w : List Bool) (j : Nat),
      (marker b).fires (run (code.row (bits n v w)) j) ↔ j=t ∧ v=b := by
  refine ⟨2*m+1,endTime (2*m+1),by unfold endTime;omega,?_⟩
  intro v w j
  rw [detector,show 2*m+1+1=2*(m+1) by omega,pair]

end Alarm
end Rule30.Quick.Seven.Library.Carrier
