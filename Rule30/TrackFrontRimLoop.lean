import Rule30.TrackFrontRimResult

namespace Rule30.TrackFront.Rim
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short crop)
open Center (word_bit)
open Coupler.Wicket.Compact (two)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 600000

variable {x : Row} {a : Int} {k n t v w z : Nat}

/-! Even with an unconstrained external column, extending the
chart by two sites while retaining its initial prefix is impossible. -/

open Coupler.Wicket.Compact (Loop Same literal)

def narrow (z : Nat) : Nat → List Nat
  | 0 => (List.range 4).map (fun i => z + 2^44*i)
  | t+1 => unique ((narrow z t).flatMap fun w =>
       [advance (45-t) w, advance (45-t) (w+2^(46-t))])

variable {r : Nat → Row}

theorem stage (e : word (r 0) a 44=z) (d : t≤22)
    (f : ∀u<22,Same a 46 (step (r u)) (r (u+1))) :
    word (r t) (a+↑t) (46-t) ∈ narrow z t := by
  induction t with
  | zero =>
    have g := slice (r 0) a (show 0+44≤46 by decide)
    simp at g
    have b := short (r 0) a 46
    rw [narrow]
    apply List.mem_map.mpr
    refine ⟨word (r 0) a 46 / 2^44,List.mem_range.mpr (by omega),?_⟩
    rw [← e,g]
    simp [Nat.mod_add_div]
  | succ t ih =>
    have y : Same (a+↑(t+1:Nat)) (46-(t+1)) (step (r t)) (r (t+1)) :=
        fun i l => f t d i (by omega)
    rw [← literal y (Nat.le_refl _),narrow,Int.natCast_succ,← Int.add_assoc]
    apply retain
    apply List.mem_flatMap.mpr
    refine ⟨_,ih (by omega),?_⟩
    rw [show 46-(t+1)=45-t by omega,show 46-t=45-t+1 by omega]
    exact onward ..

def blocked (p : Nat) := (narrow (tailBits p) 22).all
    fun w => w%2^22 != (two p >>> 176)%2^22

theorem stop : blocked 0=true ∧ blocked 11=true := by decide +kernel

theorem strict {p : Nat} (h : blocked p=true)
    (f : Loop r a n 2) (e : word (r 0) a 198=two p%2^198) : n<200 := by
  by_cases d : 200≤n
  · have y := stage (r:=r) (piece e (show 154+44≤198 by decide)) (show 22≤22 by decide)
        (fun t g i l => f.rule t g i (by omega))
    have b := List.all_eq_true.mp h _ y
    have c := (literal f.closes (show 198≤n by omega)).trans e
    have g := piece c (show 176+22≤198 by decide)
    have q := slice (r 22) (a+↑(154:Nat)+↑(22:Nat)) (show 0+22≤46-22 by decide)
    rw [show a+↑(154:Nat)+↑(22:Nat)+↑(0:Nat)=a+↑(176:Nat) by omega,
      Nat.shiftRight_zero,show 22=11*2 by decide,g] at q
    exact False.elim ((bne_iff_ne.mp b) q.symm)
  omega

theorem frontier (a : Int) :
    (∃r,Loop r a 199 2 ∧ word (r 0) a 198=two 0%2^198) ∧
    ∀ n r,Loop r a n 2 → word (r 0) a 198=two 0%2^198 → n≤199 := by
  refine ⟨⟨_,Coupler.Wicket.Compact.fromChart (external a),?_⟩,
    fun n r f e => Nat.le_of_lt_succ (strict stop.1 f e)⟩
  rw [Coupler.Wicket.Compact.packed]
  decide +kernel

/-- The physical witness changes exactly the seven easternmost cells. -/
theorem changes : (modified ^^^ two 0)%2^198=127*2^191 := by decide

end Rule30.TrackFront.Rim
