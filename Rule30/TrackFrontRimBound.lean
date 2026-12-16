import Rule30.TrackFrontRim

namespace Rule30.TrackFront.Rim
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short crop)
open Center (word_bit)
open Coupler.Wicket.Compact (two)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 600000

variable {x : Row} {a : Int} {k n t v w z : Nat}

theorem onward (x : Row) (a : Int) (n : Nat) :
    let u := word x a (n+1)
    word (step x) (a+1) n ∈ [advance n u, advance n (u+2^(n+1))] := by
  dsimp only
  rw [tick]
  have h := Nat.mod_add_div (word x a (n+2)) (2^(n+1))
  rw [crop] at h
  have b : word x a (n+2) / 2^(n+1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),Nat.mul_comm,← Nat.pow_succ]
    exact short ..
  have j : ∀ q : Nat, q<2 → q=0 ∨ q=1 := by omega
  rcases j _ b with e|e <;> rw [e] at h <;>
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at h <;> simp [← h]

theorem reach (e : word x a 44=z) (d : t≤22) :
    word (run x t) (a+↑t) (48-t) ∈ pool z t := by
  induction t with
  | zero =>
    have f := slice x a (show 0+44≤48 by decide)
    simp at f
    have b := short x a 48
    rw [pool]
    apply List.mem_map.mpr
    refine ⟨word x a 48 / 2^44,List.mem_range.mpr (by omega),?_⟩
    rw [← e,f]
    simp [run,Nat.mod_add_div]
  | succ t ih =>
    rw [pool,run,Int.natCast_succ,← Int.add_assoc]
    apply retain
    apply List.mem_flatMap.mpr
    refine ⟨_,ih (by omega),?_⟩
    rw [show 48-(t+1)=47-t by omega,show 48-t=47-t+1 by omega]
    exact onward ..

theorem piece (h : word x a t=v%2^t) (l : k+n≤t) :
    word x (a+↑k) n = (v >>> k)%2^n := by
  rw [slice x a l,h]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    Nat.testBit_shiftRight,Nat.testBit_mod_two_pow]
  by_cases b : j<n
  · rw [decide_eq_true (show k+j<t by omega),Bool.true_and]
  simp [b]

theorem initial (e : word x a t=v%2^t) (l : k≤t) : word x a k=v%2^k := by
  simpa using piece e (k:=0) (n:=k) (by omega)

theorem exclude {p : Nat} (h : fails p n=true) (l : n≤22)
    (e : word x a 198=two p%2^198) :
    word (run x 22) a (176+n) ≠ word x a (176+n) := by
  intro g
  have c := reach (piece e (show 154+44≤198 by decide)) (show 22≤22 by decide)
  have b := List.all_eq_true.mp h _ c
  have f := piece (g.trans (initial e (by omega))) (show 176+n≤176+n by omega)
  have r := slice (run x 22) (a+↑(154:Nat)+↑(22:Nat)) (show 0+n≤48-22 by omega)
  rw [show a+↑(154:Nat)+↑(22:Nat)+↑(0:Nat)=a+↑(176:Nat) by omega,
      Nat.shiftRight_zero,f] at r
  exact (bne_iff_ne.mp b) r.symm

end Rule30.TrackFront.Rim
