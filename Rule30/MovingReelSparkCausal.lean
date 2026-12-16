import Rule30.MovingReelSparkEdit

/-!
The same single-site intervention works at either high, uniformly
in the delay and all pending inputs. These diagnostics do not enter
the autonomous exhaustion proof.
-/
namespace Rule30.MovingReel.Spark
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Growth (replace)
open Rotor.Front.Pair.Compass.Queue.Flare (lit first)
open Center.Reverse (word)
open Cancel.Feedback
open Cascade (Ready mask)

variable {z : Row} {s n k : Nat} {u v : Word} {a : Bool}

theorem Port.waiting (h : Port z s n u a) (l : k+8≤clock n) : ¬lit (run z k) := by
  by_cases g : k<s
  · exact h.dark _ g
  have p (j : Int) (r : -2≤j) := h.shadow (j:=j) (show s≤k by omega) (by omega)
  rw [lit,p _ (by decide),p _ (by decide),p _ (by decide),p _ (by decide)]
  cases a
  · rw [←lit,baseline,if_neg (by decide),←run_add]
    exact (Cascade.background _).quiet (by decide) (by unfold Cancel.color;omega)
  rw [←lit,baseline,if_pos rfl]
  exact (h.ready.2.after _).1.quiet (by decide) (by unfold Cancel.color;omega)

theorem Port.result (h : Port z s n (true::u) a) (l : k≤20) :
    lit (run (run z (clock n)) k) ↔ a=true ∧ k=20 := by
  rw [←run_add]
  cases a
  · exact iff_of_false (h.write.waiting (by rw [(dates _).1,(dates _).1];omega))
      (by simp)
  have f := h.exit
  by_cases q : k=20
  · rw [q,show clock n+20=477+143*n by rw [(dates n).1];omega]
    exact iff_of_true f.1 ⟨rfl,rfl⟩
  exact iff_of_false (f.2 _ (by rw [(dates n).1];omega)) (by simp [q])

theorem edited (h : u.count true=a.toNat) (v : Word) :
    Inside (altered (run (seed (u++true::v)) (clock u.length))) a 0 := by
  rw [Inside,front,List.mem_singleton,show 34-0=34 by decide,show (-22:Int)+↑(0:Nat)= -22 by decide]
  apply Center.words_equal
  intro j l
  rw [altered,altered,replace,replace,contact h _ (by decide) (by decide),
    contact h _ (by omega) (by omega)]

theorem causal (h : u.count true=a.toNat) (v : Word) :
    let row := run (seed (u++true::v)) (clock u.length)
    row 5=true ∧ row 9=a ∧ run row 11 6=a ∧ run (altered row) 11 6=(!a) ∧
      ∀k≤20,(lit (run row k) ↔ a=true ∧ k=20) ∧
        (lit (run (altered row) k) ↔ a=false ∧ k=20) := by
  obtain ⟨_,p⟩ := reached h (true::v)
  have c := p.logic.1
  rw [(dates _).2,run_add,Bool.and_true] at c
  exact ⟨p.pins.2,p.pins.1,c,(edited h _).carry,fun _ l=>⟨p.result l,(edited h _).hits l⟩⟩

theorem veto (h : u.count true=1) (v : Word) :
    let row := run (seed (u++true::v)) (clock u.length)
    first row 20 ∧ first (replace row 4 false) 17 ∧
      ∀k≤20,¬lit (run (replace row 5 false) k) := by
  obtain ⟨s,p⟩ := reached (a:=true) h (true::v)
  let z := seed (u++true::v)
  let n := u.length
  have l : s≤visit 0 (key n) := Nat.le_trans (Nat.le_add_right _ _) p.room
  have r : Ready 0 s (key n::slots (n+1) v) (run z s) := p.ready
  have g := (r.ideal.contact l).intervene (armed n)
  have e : Cascade.Division.Agree (run z (clock n))
      (run (Cascade.model 0 s (key n) (run z s)) (visit 0 (key n)-s)) := by
    intro j u
    rw [←(r.mount l).above (by unfold Cascade.gap finish;omega),←run_add,Nat.add_sub_of_le l]
    rfl
  exact ⟨e.first (by decide) g.1,(e.set _ _).first (by decide) g.2.1,
    fun t b f=>g.2.2 t b ((Rotor.Front.Pair.Compass.Growth.Counter.Stop.fires _).mpr
      (((e.set 5 false).same b).mp f))⟩

end Rule30.MovingReel.Spark
