import Rule30.CompassRun
import Rule30.CenterGap

/-!
The period-101 stock synchronizes every backward step with a bounded
margin. A finite list of commands followed by ordinary travel retains
the very same left period in the same phase at the initial time.
-/
namespace Rule30.Rotor.Front.Pair.Compass
open Ruler

variable {p : Program} {i c m n : Nat}

def Ends (p : Program) (n : Nat) : Prop := ∀ j, n≤j → p j=false

private theorem plain (h : Ends p i) (d : Nat) (t : Nat) (le : t≤820) :
    supply p i d t=stock t (-939-d) := by
  induction d using Nat.strongRecOn generalizing i t with
  | ind d ih =>
    match d with
    | 0 => rw [supply];rfl
    | 1 => rw [supply];rfl
    | d+2 =>
      have final : supply p i (d+2) 820=stock 820 (-939-↑(d+2:Nat)) := by
        have e := stock.shift 1 0 (-1-d)
        rw [show (820:Nat)*1+0=820 by decide,
          show (-1:Int)-d-940*↑(1:Nat)= -939-↑(d+2:Nat) by omega] at e
        rw [e,supply.target,material]
        split
        · rw [card,h _ (by omega),Bool.false_and,Bool.xor_false]
        rw [ih _ (by omega) (show Ends p (i+1) from fun j lo => h j (by omega)) _ (by decide)]
        congr 1
        omega
      have back (k : Nat) (lo : k≤820) :
          supply p i (d+2) (820-k)=stock (820-k) (-939-↑(d+2:Nat)) := by
        induction k with
        | zero => exact final
        | succ k prev =>
          have e := prev (by omega)
          rw [show 820-k=820-(k+1)+1 by omega,
            supply.next _ _ _ (by omega),stock.next,
            ih (d+1) (by omega) h _ (by omega),ih d (by omega) h _ (by omega),
            show (-939:Int)-↑(d+2:Nat)+1= -939-↑(d+1:Nat) by omega,
            show (-939:Int)-↑(d+2:Nat)+2= -939-d by omega,Bool.xor_left_inj] at e
          exact e
      have e := back (820-t) (by omega)
      rwa [show 820-(820-t)=t by omega] at e

theorem Ends.clean (h : Ends p i) (d : Nat) :
    material p i d=stock 0 (-1-d) := by
  rw [material]
  split
  · rw [card,h _ (by omega),Bool.false_and,Bool.xor_false]
  rw [plain h _ _ (by decide)]
  congr 1
  omega

open Center.Reverse

set_option maxRecDepth 20000 in
set_option maxHeartbeats 14000000 in
private theorem undo : ∀ p : Fin 101, ∀ e : Fin 4,
    (Center.Reverse.invert (Center.Reverse.word bit (p.val+11) 24) e.val 24).testBit 0=bit p.val := by
  decide +kernel

private theorem word_eq (x y : Row) (j l : Int) (n : Nat)
    (h : ∀ k : Nat, k<n → x (j+k)=y (l+k)) :
    Center.Reverse.word x j n=Center.Reverse.word y l n := by
  induction n generalizing j l with
  | zero => rfl
  | succ n ih =>
    have e : x j=y l := by simpa using h 0 (by omega)
    rw [Center.Reverse.word,Center.Reverse.word,e,ih (j+1) (l+1)]
    intro k hk
    rw [show j+1+↑k=j+↑(k+1:Nat) by omega,show l+1+↑k=l+↑(k+1:Nat) by omega]
    exact h _ (by omega)

private theorem recover (x : Row) (j : Int) (p : Fin 101)
    (hs : ∀ k : Nat, k<24 → Rule30.step x (j+1+k)=bit (p.val+11+k)) :
    x j=bit p.val := by
  have e := undo p ⟨Center.Reverse.word x (j+24) 2,short _ _ _⟩
  have a := word_eq (Rule30.step x) bit (j+1) (p.val+11) 24 hs
  rw [← a] at e
  change (Center.Reverse.invert (Center.Reverse.word (Rule30.step x) (j+1) 24) (Center.Reverse.word x (j+↑(24:Nat)) 2) 24).testBit 0=_ at e
  rw [invert_ok,Center.word_bit _ _ (show 0<24+2 by decide),Int.natCast_zero,Int.add_zero] at e
  exact e

theorem recover_left (x : Row) (t : Nat) (a : Int)
    (clear : ∀ j<a, frame x t j=stock t j) :
    ∀ j<a-24*t, x j=stock 0 j := by
  induction t generalizing a with
  | zero => simpa [origin] using clear
  | succ t ih =>
    intro j lo
    apply ih (a-24) _ _ (by omega)
    intro k hk
    let p : Fin 101 := ⟨((95+k+11*t)%101).toNat,by omega⟩
    have e : (p.val:Int)=(95+k+11*t)%101 := by dsimp [p];omega
    rw [stock,bit.same (j:=p.val) (by omega)]
    apply recover
    intro u hu
    have v := clear (k+u) (by omega)
    rw [add,frame,run,run] at v
    rw [show k+1+↑u=k+↑u+↑(1:Nat) by omega,v,stock]
    apply bit.same
    omega

theorem fixed (h : Ends p n) (c : Nat) (j : Int) (lo : j< -20620*n) :
    seed p c j=stock 0 j := by
  apply recover_left (seed p c) (820*n) (-940*n) _ _ (by omega)
  intro k hk
  have u := (ready p c n).2 (-1-k-940*n).toNat
  rw [checkpoint,shift,h.clean,
    show (-1:Int)-↑(-1-k-940*n).toNat+ -940*n=k by omega,stock] at u
  rw [u,stock]
  apply bit.same
  omega

end Rule30.Rotor.Front.Pair.Compass
