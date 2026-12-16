import Rule30.DoubleRelayBobbinTrackSim
import Rule30.DoubleRelayBobbinTrackTrim

/-! A nonerasing selector. In the odd-position sweep each discarded
position emits a zero, and selected high positions emit P. At an
aligned boundary the output is a leading zero and a substitution by
P with a trailing zero. All-zero words converge to a two-sweep cycle. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine State)
set_option Elab.async false

def machine (P : Word) : Machine where
  delta _ _ := true
  out p q b := if !p then (if q then [] else [b]) else if q then [false] else if b then P else []

theorem halve (P w : Word) :
    (machine P).turn (false,w)=(decide (w.length%2=1),thin w) := by
  induction w using thin.induct with
  | case1 => rfl
  | case2 a => rfl
  | case3 a b w ih =>
    have e : (machine P).turn (false,a::b::w)=
        let s := (machine P).turn (false,w)
        (s.1,a::s.2) := rfl
    rw [e,ih,thin,List.length_cons,List.length_cons,show (w.length+1+1)%2=w.length%2 by omega]

theorem pair (P : Word) (a b : Bool) (w : Word) :
    (machine P).turn (true,a::b::w)=
      let s := (machine P).turn (true,w)
      (s.1,false::((if b then P else [])++s.2)) := rfl

theorem substitute (P w : Word) (odd : w.length%2=1) :
    (machine P).turn (true,w)=(false,[false]++(thin w.tail).flatMap (emit (P++[false]))) := by
  induction w using thin.induct with
  | case1 => contradiction
  | case2 a => rfl
  | case3 a b w ih =>
    have q : thin (a::b::w).tail=b::thin w.tail := by cases w <;> rfl
    rw [List.length_cons,List.length_cons] at odd
    rw [pair,ih (by omega),q,List.flatMap_cons]
    cases b <;> simp [emit,List.append_assoc]

private theorem down (P w : Word) (h n : Nat) (l : w.length=2^h*n) :
    ∃u : Word,(machine P).state (false,w) h=(false,u) ∧ u.length=n ∧
      ∀i : Nat,u[i]?=w[2^h*i]? := by
  induction h generalizing n with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at l
    exact ⟨w,rfl,l,fun i => by simp⟩
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at l
    obtain ⟨u,r,d,e⟩ := ih _ l
    refine ⟨thin u,?_,?_,?_⟩
    · rw [Machine.state,r,halve,d,show (2*n)%2=0 by omega];rfl
    · rw [thin_length,d];omega
    intro i
    rw [thin_at,e,Nat.pow_succ,Nat.mul_assoc]

theorem selected (P w : Word) (h : Nat) (l : w.length%2^(h+2)=2^h) :
    (machine P).state (false,w) (h+2)=(false,[false] ++ Track.Select (P++[false]) w h) := by
  let t := w.length/2^(h+2)
  have e : w.length=2^h*(4*t+1) := by
    rw [Nat.mul_succ,←Nat.mul_assoc,←(quarters h).1,←l]
    exact (Nat.div_add_mod _ _).symm
  obtain ⟨u,r,d,f⟩ := down P w _ _ e
  have a : (thin u).length%2=1 := by rw [thin_length,d];omega
  have b : thin (thin u).tail=pick (2^(h+2)) (2^(h+1)) w := by
    apply List.ext_getElem?
    intro i
    rw [thin_tail,thin_at,f,pick_at_of_pos (Nat.two_pow_pos _),
      show 2*(2*i+1)=4*i+2 by omega,Nat.mul_add,←Nat.mul_assoc,←(quarters h).1,Nat.pow_succ 2 h]
  rw [Machine.state,Machine.state,r,halve,d,decide_eq_true (by omega : (4*t+1)%2=1),
    substitute P _ a,b]
  rfl

theorem retain (P : Word) (s : State) : s.2.length≤2*((machine P).turn s).2.length := by
  rcases s with ⟨p,w⟩
  cases p
  · rw [halve]
    simp only [thin_length]
    omega
  induction w using thin.induct with
  | case1 => exact Nat.zero_le _
  | case2 a => exact (by decide : 1≤2)
  | case3 a b w ih =>
    rw [pair]
    simp only [List.length_cons,List.length_append] at ih ⊢
    omega

theorem wide (P : Word) (s : State) (j : Nat) :
    s.2.length≤2^j*((machine P).state s j).2.length := by
  induction j with
  | zero => simp [Machine.state]
  | succ j ih =>
    rw [Machine.state,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans ih (Nat.mul_le_mul_left _ (retain P _))

theorem prior (P w : Word) (h : Nat) (_l : w.length%2^(h+2)=2^h)
    (b : 2*2^(h+2)≤w.length) (i : Nat) (p : i<h+2) :
    2≤((machine P).state (false,w) i).2.length := by
  apply Nat.le_of_not_gt
  intro z
  have a : ((machine P).state (false,w) i).2.length≤1 := by omega
  have u := Nat.le_trans (wide P (false,w) i) (Nat.mul_le_mul_left _ a)
  rw [Nat.mul_one] at u
  change w.length≤2^i at u
  have := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt p)
  have := Nat.two_pow_pos (h+2)
  omega

theorem zero_turn (P : Word) (p : Bool) (n : Nat) :
    (machine P).turn (p,Z n)=(p ^^ decide (n%2=1),Z ((n+1)/2)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => cases p <;> rfl
    | 1 => cases p <;> rfl
    | n+2 =>
      have e : (machine P).turn (p,Z (n+2))=
          let s := (machine P).turn (p,Z n)
          (s.1,false::s.2) := by
        rw [Z,List.replicate_succ,List.replicate_succ]
        cases p <;> rfl
      rw [e,ih n (by omega),show (n+2)%2=n%2 by omega,
        show (n+2+1)/2=(n+1)/2+1 by omega,Z,Z,List.replicate_succ]

theorem converge (P : Word) (p : Bool) (n : Nat) (h : 0<n) :
    ∃k,(machine P).state (p,Z n) k=(false,[false]) := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases a : n=1
    · subst n
      cases p
      · exact ⟨0,rfl⟩
      exact ⟨1,rfl⟩
    obtain ⟨k,v⟩ := ih ((n+1)/2) (by omega) (p ^^ decide (n%2=1)) (by omega)
    refine ⟨1+k,?_⟩
    rw [Machine.advance,Machine.state,Machine.state,zero_turn,v]

theorem repeat_pair (P : Word) (i : Nat) :
    (machine P).state (false,[false]) (2*i)=(false,[false]) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,Machine.advance,ih]
    rfl

theorem allzero (P : Word) (n : Nat) :
    ∃k,∀i,(machine P).state (false,false::Track.Z n) (k+2*i)=(false,[false]) := by
  obtain ⟨k,v⟩ := converge P false (n+1) (by omega)
  rw [Z,List.replicate_succ,←Z] at v
  exact ⟨k,fun i => by rw [Machine.advance,v,repeat_pair]⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch
