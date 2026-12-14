import Rule30.CompassQueueStationGate

/-!
All Queue tests down to the cut survive the splice. The old labels
and cleared-band comparisons are checked on actual rows.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Station
open Pulse (Word)
open CTS (Program)
open Ruler (frame)

def view (p : Program) (w : Word) (k n : Nat) : Row :=
  let r := (panel p).tap k
  fun i => splice p w r n (start n-r+i)

def Same (q : Panel) (k : Nat) (x y : Row) := ∀ i, q.tap k≤i → x i=y i

theorem opened (p : Program) (w : Word) (k n : Nat) :
    Same (panel p) k (view p w k n) (install p 0 w) := by
  intro i a
  have b := retained p w _ n 0 i a
  rw [Ruler.origin,Ruler.origin,Queue.encoded] at b
  exact b

theorem atSite (p : Program) (w : Word) (k n t : Nat) (i : Int) :
    frame (view p w k n) t i=
      run (splice p w ((panel p).tap k) n) t (start n-(panel p).tap k+i+↑t) := by
  induction t generalizing i with
  | zero => simp [Ruler.origin,run,view]
  | succ t ih =>
    rw [frame,run,Rule30.step]
    have a (j : Int) := ih (j-↑t)
    simp only [frame,Int.sub_add_cancel] at a
    rw [a,a,a,run,Rule30.step]
    congr 2 <;> omega

namespace Same
variable {q : Panel} {k j t : Nat} {x y z u : Row}

theorem later (a : Same q k x y) (t : Nat) : Same q k (q.after x t) (q.after y t) :=
  Ruler.same a _

theorem tap (a : Same q k x y) (b : j≤k) : x (q.tap j)=y (q.tap j) := by
  apply a
  rcases Nat.eq_or_lt_of_le b with e|e
  · rw [e];omega
  exact Int.le_of_lt (q.decreasing e)

theorem compare (a : Same q k x y) (b : Same q k z u) (h : j≤k) :
    q.matchesAt x z j=q.matchesAt y u j := by
  have l : q.tap k≤q.tap j := by
    rcases Nat.eq_or_lt_of_le h with e|e
    · rw [e];omega
    exact Int.le_of_lt (q.decreasing e)
  rw [Bool.eq_iff_iff,q.band,q.band]
  constructor <;> intro g i lo hi
  · rw [←a i (by omega),←b i (by omega)];exact g i lo hi
  rw [a i (by omega),b i (by omega)];exact g i lo hi

theorem clear (a : Same q k x y) (h : j≤k) : q.clear j x=q.clear j y :=
  a.compare (fun _ _ => rfl) h

theorem restored (a : Same q k x y) (b : Same q k z u) (h : j≤k)
    (g : q.Restore y j u t) : q.Restore x j z t := by
  refine ⟨g.1,?_,?_⟩
  · dsimp only
    rw [(b.later _).compare a h]
    exact g.2.1
  intro i lo hi
  dsimp only
  rw [(b.later _).compare a h]
  exact g.2.2 i lo hi

theorem first (a : Same q k x y) (h : j≤k) (g : q.First y (q.clear j) t) :
    q.First x (q.clear j) t := by
  refine ⟨g.1,?_,?_⟩
  · rw [(a.later _).clear h]
    exact g.2.1
  intro i lo hi
  rw [(a.later _).clear h]
  exact g.2.2 i lo hi

theorem mark (a : Same q k x y) (h : j≤k) {m : Nat} (g : q.Marks j m y t) :
    q.Marks j m x t := by
  induction m generalizing x y t with
  | zero => exact g
  | succ m ih =>
    rw [Panel.Marks] at g ⊢
    obtain ⟨i,d,l,e,p⟩ := g
    exact ⟨i,d,a.first h l,e,ih (a.later _) p⟩

theorem pop (a : Same q k x y) (h : j+2≤k) {b : Option Bool}
    (g : q.Pop y j b t) : q.Pop x j b t := by
  obtain ⟨p,i,lo,v⟩ := g
  have u : j≤k := by omega
  refine ⟨⟨(a.clear u).trans p.1,(a.tap u).trans p.2⟩,i,a.first u lo,?_⟩
  dsimp only at v ⊢
  rw [(a.later _).tap (by omega : j+1≤k)]
  split at v
  · next e =>
    rw [if_pos e]
    obtain ⟨m,l,f,z⟩ := v
    exact ⟨m,(a.later _).first (by omega) l,f,by rw [((a.later _).later _).tap h];exact z⟩
  next e => rw [if_neg e];exact v

theorem found {l : Nat} {w : Word} (a : Same q k x (q.deck j w)) (h : l+2≤k)
    (g : q.Search (q.deck j w) l t) : q.Search x l t := by
  induction w generalizing j t x with
  | nil =>
    cases g with
    | stop b => exact .stop (a.pop h b)
    | more b _ =>
      have := (q.uniquePop b (q.endMark _)).2.1
      contradiction
  | cons b w ih =>
    have u : j+2≤k := by
      have d := (q.measured g).1
      rw [limit] at d
      omega
    cases g with
    | stop c =>
      have := (q.uniquePop c (q.symbol j b w)).2.1
      contradiction
    | more c r =>
      obtain ⟨_,_,rfl⟩ := q.uniquePop c (q.symbol j b w)
      have z := a.later (skip j b)
      rw [q.advance] at z r
      exact .more (a.pop u (q.symbol j b w)) (ih z r)

end Same
end Rule30.Rotor.Front.Pair.Compass.Queue.Station
