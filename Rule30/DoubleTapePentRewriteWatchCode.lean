import Rule30.DoubleTapePentRewriteWatchEnd

/-!
Two finite forms of the same program. The full patch with stock exterior
settles every time, including after a late edit. The smaller window admits
arbitrary exterior cells through the last opening.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite.Watch.End
open Routing.Op
set_option Elab.async false

def erase (m : Nat) (ps : List Pass) := duration m ps+404*(3*m+1)

def encoder (m : Nat) (p : List Bool → List Pass) (q : List Bool → Bool) :=
  Seal.encode 22 (fun w => row m (p w) (q w)) (fun w => erase m (p w))

variable {m t d : Nat} {q : Bool} {x : Row} {ps us : List Pass} {p : Pass}

theorem Ready.advance (a : Ready m (us++ps) x q) (h : fits m (us++ps)) :
    Ready m ps (run x (duration m us)) (result us q) := by
  induction us generalizing x q with
  | nil => exact a
  | cons p us ih =>
    rw [duration,run_add,result]
    exact ih (a.step h) (fits.tail (p:=p) (ps:=us++ps) h)

theorem Ready.last (a : Ready m ps x q) (h : fits m ps) :
    Ready m [] (run x (duration m ps)) (result ps q) :=
  Ready.advance (us:=ps) (by simpa using a) (by simpa using h)

theorem terminal (h : fits m ps) (q : Bool) :
    let y := run (row m ps q) (erase m ps)
    Down y Three.Finish.last ∧ ∃ r, Three.Mode y r := by
  dsimp only
  rw [erase,run_add]
  exact ((start m ps q).last h).consume

theorem blank (m : Nat) (ps : List Pass) (q : Bool) (j : Int) (hi : 22≤j) :
    row m ps q j=false := by
  rw [row,if_neg (by omega),Three.select,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact Three.seed_blank _ _ hi

theorem physical (m : Nat) (p : List Bool → List Pass) (q : List Bool → Bool)
    (w : List Bool) (h : fits m (p w)) : (encoder m p q).row w=row m (p w) (q w) :=
  Seal.physical w (blank m (p w) (q w)) (terminal h (q w))

theorem output (m : Nat) (p : List Bool → List Pass) (q : List Bool → Bool)
    (w : List Bool) (h : fits m (p w)) (t : Nat) :
    (alarm m).fires (run ((encoder m p q).row w) t) ↔ fires m (p w) (q w) t := by
  rw [physical _ _ _ _ h]
  exact report h _ _

theorem resume (h : fits m ps) (a : Ready m ps (run x d) q) (lim : d≤1212*m) (t : Nat) :
    (alarm m).fires (run x t) ↔ ∃ k, t=d+k ∧ fires m ps q k := by
  by_cases lt : t<d
  · exact iff_of_false (a.no_early lim lt) (by rintro ⟨_,e,_⟩;omega)
  have b := a.report h (t-d)
  rw [←run_add,Nat.add_sub_of_le (by omega : d≤t)] at b
  rw [b]
  refine ⟨fun v => ⟨_,(Nat.add_sub_of_le (by omega)).symm,v⟩,?_⟩
  rintro ⟨k,e,v⟩
  rwa [show t-d=k by omega]

theorem edited (h : fits m (us++p::ps)) (q : Bool) (t : Nat) :
    let x := run (row m (us++p::ps) q) (duration m us+wait m)
    let b := active (p.output (!(p.digit ^^ result us q)))
    (alarm m).fires (run (p.change x) t) ↔
      ∃ k, t=p.period-p.date+k ∧ fires m ps b k := by
  have a := Ready.advance (us:=us) (ps:=p::ps) (start _ _ q) h
  have r : fits m (p::ps) := ⟨h.1,fun _ e => h.2 _ (List.mem_append.mpr (.inr e))⟩
  have v := Pass.switched (p:=p) a.launch.1 a.launch.2
  dsimp only
  rw [run_add]
  exact resume r.tail ⟨v.lower,_,small v.phase (r.small _),high_trit _⟩
    (by have := r.bound;omega) t

def Patch (m : Nat) (ps : List Pass) (q : Bool) (x : Row) :=
  ∀ i : Int, -2-↑(erase m ps)≤i → i<40 → x i=row m ps q i

theorem Patch.complete (a : Patch m ps q x) :
    ∃ y, Ready m ps y q ∧ ∀ i : Int, -2-↑(erase m ps)≤i → x i=y i := by
  let y : Row := fun i => if i< -2 then row m ps q i else x i
  obtain ⟨r,b,e⟩ := (start m ps q).2
  refine ⟨y,⟨?_,r,b.window ?_,e⟩,?_⟩
  · intro j hi
    rw [shift,show y (j+ -2)=row m ps q (j+ -2) from if_pos (by omega)]
    exact (start m ps q).1 j hi
  · intro i lo hi
    exact (if_neg (by omega) : y i=x i).trans (a _ (by omega) hi)
  intro i lo
  unfold y
  split
  · exact a _ lo (by omega)
  rfl

theorem Patch.finite (a : Patch m ps q x) (h : fits m ps) (le : t≤duration m ps) :
    (alarm m).fires (run x t) ↔ fires m ps q t := by
  obtain ⟨y,b,e⟩ := a.complete
  have same (j : Int) (lo : -2-↑(Three.Safe.size (3*m))≤j) : run x t j=run y t j := by
    have v := Ruler.same e t (j-↑t) (by unfold Three.Safe.size at lo;unfold erase;omega)
    rwa [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at v
  rw [←b.report h,alarm,Three.Safe.hit,Three.Safe.hit]
  exact ⟨fun v => Three.Report.End.copy v (fun _ i => (same _ i).symm),
    fun v => Three.Report.End.copy v same⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite.Watch.End
