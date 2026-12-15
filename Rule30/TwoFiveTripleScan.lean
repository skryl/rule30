import Rule30.TwoFiveTripleDigit

/-!
Iteration on one arbitrary binary word, including the three physical
writes, the terminal status packet and every intermediate suffix.
-/
namespace Rule30.Two.Feedback.Five.Triple
open Recurrent Control Rule30.Packet Routing.Op
open PairLatch (value terminal exact_borrow)
open Tandem (take subtract)
set_option Elab.async false

def serial (p : Stage) : List Bool → Device
  | [] => Device.skip
  | d::w => (gate p d).seq (serial (advance p) w)

def final (p : Stage) : Nat → Stage
  | 0 => p
  | n+1 => final (advance p) n

def turns (p : Stage) : Nat → Nat
  | 0 => 0
  | n+1 => cost p+turns (advance p) n

def samples (x : Row) (p : Stage) (g : Row → Bool) : Nat → List Bool
  | 0 => []
  | n+1 => g (frame x 1)::samples (frame x (cost p)) (advance p) g n

def source (x : Row) (p : Stage) := samples x p (fun z => z (-1))
def first (x : Row) (p : Stage) := samples x p (fun z => run z 2 1)
def second (x : Row) (p : Stage) := samples x p (fun z => run z 3 2)
def third (x : Row) (p : Stage) := samples x p (fun z => !run z 4 3)

def middle (w : List Bool) (b c : Bool) := subtract (subtract w b) c

structure Active (x y : Row) (p : Stage) (w : List Bool) (b c f : Bool) : Prop where
  legal : Legal p b c f=true
  live : (serial p w).Live x y (label p b c f)

theorem duration_all (p : Stage) (w : List Bool) : (serial p w).cost=turns p w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons d w ih => rw [serial,Device.cost_seq,duration,ih,List.length_cons,turns]

theorem high (n : Nat) : final 2 n=2 ∧ turns 2 n=7*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [final,turns,show advance 2=2 by rfl,show cost 2=7 by rfl,ih.1,ih.2]
    exact ⟨rfl,by omega⟩

theorem time (n : Nat) : final 0 (n+2)=2 ∧ turns 0 (n+2)=28+7*n := by
  change final 2 n=2 ∧ 15+(13+turns 2 n)=28+7*n
  rw [(high n).2]
  exact ⟨(high n).1,by omega⟩

theorem result_all (p : Stage) (w : List Bool) (b c f : Bool) (a : Legal p b c f=true) :
    Legal (final p w.length) (terminal w b) (terminal (subtract w b) c)
      (terminal (middle w b c) f)=true ∧
    (serial p w).action (label p b c f)=label (final p w.length)
      (terminal w b) (terminal (subtract w b) c) (terminal (middle w b c) f) := by
  induction w generalizing p b c f with
  | nil => exact ⟨a,rfl⟩
  | cons d w ih =>
    rw [serial,Device.apply_seq,action _ _ _ _ _ a]
    simp only [List.length_cons,final,middle,subtract,terminal]
    exact ih _ _ _ _ (next p d b c f a)

variable {x y : Row} {d b c f : Bool} {p : Stage} {w : List Bool}

theorem Active.gate_live (h : Active x y p (d::w) b c f) :
    (gate p d).Live x (Dense.load (serial (advance p) w).tape y) (label p b c f) :=
  (Device.Live.split (d:=gate p d) (e:=serial (advance p) w) h.live).1

theorem Active.tail (h : Active x y p (d::w) b c f) :
    Active (frame x (cost p)) y (advance p) w
      (take d b) (take (d ^^ b) c) (take (d ^^ b ^^ c) f) := by
  have z := (Device.Live.split (d:=gate p d) (e:=serial (advance p) w) h.live).2
  rw [duration,action _ _ _ _ _ h.legal] at z
  exact ⟨next _ _ _ _ _ h.legal,z⟩

theorem Active.suffix {u v : List Bool} (h : Active x y p (u++v) b c f) :
    Active (frame x (turns p u.length)) y (final p u.length) v
      (terminal u b) (terminal (subtract u b) c) (terminal (middle u b c) f) := by
  induction u generalizing x p b c f with
  | nil => rw [List.length_nil,turns,frame_zero];exact h
  | cons d u ih =>
    rw [List.length_cons,turns,frame_add]
    simp only [final,middle,subtract,terminal]
    exact ih h.tail

theorem Active.held (h : Active x y p w b c f) :
    Held (frame x (turns p w.length)) y (label (final p w.length)
      (terminal w b) (terminal (subtract w b) c) (terminal (middle w b c) f)) := by
  have z := (serial p w).run h.live
  rw [(result_all _ _ _ _ _ h.legal).2] at z
  rw [←duration_all]
  exact z

theorem Active.words (h : Active x y p w b c f) :
    source x p w.length=w ∧
    first x p w.length=subtract w b ∧
    second x p w.length=subtract (first x p w.length) c ∧
    third x p w.length=subtract (second x p w.length) f := by
  induction w generalizing x p b c f with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons d w ih =>
    obtain ⟨a,e,g,k⟩ := ih h.tail
    obtain ⟨l,m,_,n,_,r⟩ := digit h.legal h.gate_live
    simp only [source,first,second,third] at a e g k ⊢
    simp only [List.length_cons,samples,l,r,n,m,a,e,g,k,subtract]
    simp

theorem Active.equations (h : Active x y p w b c f) :
    let a := first x p w.length
    let z := second x p w.length
    let u := third x p w.length
    value a+b.toNat=value w+2^w.length*(terminal w b).toNat ∧
    value z+c.toNat=value a+2^w.length*(terminal a c).toNat ∧
    value u+f.toNat=value z+2^w.length*(terminal z f).toNat := by
  obtain ⟨_,a,k,r⟩ := h.words
  dsimp only
  rw [r,k,a]
  have e := Tandem.balance (subtract w b) c
  have j := Tandem.balance (middle w b c) f
  simp only [middle,Tandem.length] at e j
  exact ⟨Tandem.balance _ _,e,j⟩

end Rule30.Two.Feedback.Five.Triple
