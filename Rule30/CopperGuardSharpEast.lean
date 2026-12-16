import Rule30.CopperGuardSharpNear

/-! A distant candidate would force twelve consecutive cells
across the real gate to match a translated Flare background. -/
namespace Rule30.Copper.GuardSharp
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (mask hold rearm)
open Center.Reverse (word short)
open Center (word_bit)
open GuardStamp (Until)

variable {x y : Row} {s a b i : Int} {t : Nat}

set_option maxHeartbeats 3000000 in
private theorem table : ∀k : Fin 11, ∀p : Fin 143,
    (∀j : Fin 4,bit (2+39*↑k.val+(↑j.val-4))=bit (↑p.val+(↑j.val-4))) →
      ¬allowed k.val (word bit p.val 8) := by decide +kernel

theorem copy (n : Nat) (h : ∀j : Nat, j<n → x (a+↑j)=y (b+↑j)) :
    word x a n=word y b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have z : x a=y b := by simpa using h 0 (by omega)
    rw [word,word,z,ih (a:=a+1) (b:=b+1)]
    intro j l
    rw [show a+1+↑j=a+↑(j+1:Nat) by omega,show b+1+↑j=b+↑(j+1:Nat) by omega]
    exact h _ (by omega)

theorem east (h : QuietBand x a t) (u : t≤10) (r : s≤a) (w : a+8≤b) :
    ¬Pin x s b := by
  intro f
  let p : Fin 143 := ⟨((2+a-b)%143).toNat,by omega⟩
  have eq : (p.val:Int)=(2+a-b)%143 := by unfold p;simp;omega
  have y (i : Int) (l : a-4≤i) (g : i<a+8) : x i=bit (↑p.val+(i-a)) := by
    rw [f _ (by omega) (by omega),expected,if_pos (by omega)]
    exact same (by omega)
  have e : word x a 8=word bit p.val 8 := by
    apply copy
    intro j l
    rw [y _ (by omega) (by omega),show a+↑j-a=↑j by omega]
  apply table ⟨t,by omega⟩ p _ (e ▸ allowedWord h)
  intro j
  dsimp only
  have v := y (a+(↑j.val-4)) (by omega) (by omega)
  rw [h.1.1 _ (by omega),show a+((↑j.val:Int)-4)-a=↑j.val-4 by omega] at v
  exact v

theorem pin (h : QuietBand x a t) (u : t≤10) (r : s≤a) (l : s≤b)
    (e : Pin x s b) : t=0 ∧ b=a := by
  by_cases w : b+1<a
  · exact False.elim (west h.1.1 l w e)
  by_cases z : b<a+8
  · exact near h u r l (by omega) z e
  exact False.elim (east h u r (by omega) e)

theorem excluded (h : QuietBand x a t) (u : t≤10) (r : s≤a) : ¬Match x s i := by
  rintro ⟨b,l,_,e⟩
  obtain ⟨z,p⟩ := pin h u r l (fun j g k => e j g (by omega))
  have q := e (a+3) (by omega) (by omega)
  rw [h.2 z,show a+3-b=3 by omega] at q
  contradiction

end Rule30.Copper.GuardSharp
