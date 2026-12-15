import Rule30.TwoFiveTripleFour

/-!
Four requests on one shared tape, with the same serial gate after
the first digit. A return of 3 means the requested debits succeeded.
Smaller labels measure the exact shortage.
-/
namespace Rule30.Two.Feedback.Five.Triple.Four
open Recurrent Control Rule30.Packet Routing.Op
open PairLatch (value terminal exact_borrow)
open Tandem (take subtract)
set_option Elab.async false

def serial : List Bool → Device
  | [] => Device.skip
  | d::w => (gate d).seq (Triple.serial 1 w)

def samples (x : Row) (a g : Row → Bool) : Nat → List Bool
  | 0 => []
  | n+1 => a (frame x 1)::Triple.samples (frame x 13) 1 g n

def source (x : Row) := samples x (fun z => !z (-1)) (fun z => z (-1))
def first (x : Row) := samples x (fun z => run z 3 2) (fun z => run z 2 1)
def second (x : Row) := samples x (fun z => run z 4 3) (fun z => run z 3 2)
def third (x : Row) := samples x (fun z => !run z 5 4) (fun z => !run z 4 3)

variable {x y : Row} {d : Bool} {k : Amount} {w : List Bool}

theorem tail (a : (serial (d::w)).Live x y (start k)) :
    Active (frame x 13) y 1 w (take d (B k)) (take (d ^^ B k) (C k))
      (take (d ^^ B k ^^ C k) (F k)) := by
  have b := (Device.Live.split (d:=gate d) (e:=Triple.serial 1 w) a).2
  rw [action,duration] at b
  exact ⟨next d k,b⟩

theorem words (a : (serial w).Live x y (start k)) :
    source x w.length=w ∧
    first x w.length=subtract w (B k) ∧
    second x w.length=subtract (first x w.length) (C k) ∧
    third x w.length=subtract (second x w.length) (F k) := by
  cases w with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons d w =>
    obtain ⟨u,v,h,l⟩ := (tail a).words
    have e := (Device.Live.split (d:=gate d) (e:=Triple.serial 1 w) a).1
    obtain ⟨j,r,_,m,_,n⟩ := digit e
    simp only [Triple.source,Triple.first,Triple.second,Triple.third] at u v h l
    simp [source,first,second,third,samples,j,n,m,r,u,v,h,l,subtract]

theorem duration_all (w : List Bool) (a : 2≤w.length) :
    (serial w).cost=7*w.length+12 := by
  cases w with
  | nil => simp at a
  | cons d w =>
    cases w with
    | nil => simp at a
    | cons e w =>
      rw [serial,Device.cost_seq,duration,Triple.duration_all,List.length_cons,List.length_cons,
        turns,show advance 1=2 by rfl,show cost 1=13 by rfl,(high _).2]
      simp only [List.length_cons]
      omega

theorem result (w : List Bool) (a : 2≤w.length) (k : Amount) :
    (serial w).action (start k)=label 2
      (terminal w (B k)) (terminal (subtract w (B k)) (C k)) (terminal (middle w (B k) (C k)) (F k)) := by
  cases w with
  | nil => simp at a
  | cons d w =>
    cases w with
    | nil => simp at a
    | cons e w =>
      rw [serial,Device.apply_seq,action,(result_all _ _ _ _ _ (next _ _)).2,
        List.length_cons,final,show advance 1=2 by rfl,(high _).1]
      rfl

def returned (s : State) : Amount := if s=4 then 0 else if s=2 then 1 else if s=0 then 2 else 3

theorem realize (k : Amount) : returned (start (3-k))=k := by decide +revert +kernel

theorem count (s : State) : (returned s).val=Triple.count s := by decide +revert +kernel

theorem exact (w : List Bool) (a : 2≤w.length) (k : Amount) :
    (returned ((serial w).action (start k))).val=3-(k.val-value w) := by
  rw [result w a,exact_borrow,exact_borrow,exact_borrow]
  have law : ∀ (n : Nat) (k : Amount),
      (returned (label 2 (B k && decide (n=0)) (C k && decide (n=(B k).toNat))
        (F k && decide (n=(B k).toNat+(C k).toNat)))).val=3-(k.val-n) := by
    intro n k
    have low : ∀ (j k : Amount),
        (returned (label 2 (B k && decide (j.val=0)) (C k && decide (j.val=(B k).toNat))
          (F k && decide (j.val=(B k).toNat+(C k).toNat)))).val=3-(k.val-j.val) :=
      by decide +kernel
    by_cases b : n<4
    · exact low ⟨n,b⟩ k
    have e : ∀ t : Bool, t.toNat≤1 := by decide
    rw [decide_eq_false (by omega : ¬ n=0),
      decide_eq_false (by have := e (B k);omega : ¬n=(B k).toNat),
      decide_eq_false (by have := e (B k);have := e (C k);omega : ¬n=(B k).toNat+(C k).toNat),
      Bool.and_false,Bool.and_false,Bool.and_false,show k.val-n=0 by omega]
    rfl
  simp only [Tandem.zero_first _ _ (show 0<w.length by omega),empty_middle _ _ _ a]
  exact law _ _

end Rule30.Two.Feedback.Five.Triple.Four
