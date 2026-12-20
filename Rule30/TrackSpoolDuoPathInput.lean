import Rule30.TrackSpoolDuoPathStep

/-! One physical slot per initial Twin symbol. A shadow code on
the right is a wiring tag only. The initial binary tape decodes
it to an ordinary, nonleading real cell. The last marker follows
that bank. -/
namespace Rule30.TrackSpool.Duo.Twins.Path
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
set_option Elab.async false
set_option maxHeartbeats 350000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))

def atom : Sym (Cell n) → Chunk n
  | .shadow x => (true,[.cell false x])
  | .last => (true,[.last])
  | .cell b x => (false,[.cell b x])
  | .guard => (false,[.guard])
  | .junk => (false,[.junk])

def symbols (q : Fin n) (u v : Twin.Bank) : Tape n :=
  Track.mark true (u.map (Twin.Cell.token q)) ++
    .cell false (.seam q)::(v.map (fun a => .shadow (.token q a)) ++ [.last])

def layout (q : Fin n) (u v : Twin.Bank) := (symbols q u v).map atom

theorem nonempty {u : Twin.Bank} (f : Twin.Fit s u) : u≠[] := by
  intro e
  have g := f true
  rw [e,show Twin.size true []=0 from rfl] at g
  have := Nat.two_pow_pos (Twin.value s true)
  omega

theorem flatten (q : Fin n) {u : Twin.Bank} (v : Twin.Bank) (h : u≠[]) :
    flat (layout q u v)=frame (Twin.load q u v) := by
  obtain ⟨t,u,rfl⟩ := List.exists_cons_of_ne_nil h
  have l (w : Twin.Bank) (b : Bool) :
      flat (w.map fun a => (b,[Sym.cell false (Twin.Cell.token q a)]))=
        w.map fun a => Sym.cell false (Twin.Cell.token q a) := by
    induction w with
    | nil => rfl
    | cons t w ih => rw [List.map_cons,flatCons,ih];rfl
  simp only [layout,symbols,List.map_cons,Track.mark,List.map_append,flatAppend,atom,
    flatCons,frame,Twin.load,List.cons_append,List.map_map,Function.comp_def,l,
    List.append_assoc]
  rfl

theorem format (q : Fin n) (u v : Twin.Bank) : Valid (layout q u v) := by
  rw [layout,symbols,List.map_append,List.map_cons,atom]
  refine ⟨_,_,_,rfl,?_,?_,?_,?_⟩
  · intro t h
    obtain ⟨a,e,rfl⟩ := List.mem_map.mp h
    cases u <;> simp [Track.mark] at e
    rcases e with rfl|⟨j,_,rfl⟩ <;> rfl
  · intro t h
    obtain ⟨a,e,rfl⟩ := List.mem_map.mp h
    simp at e
    rcases e with ⟨j,_,rfl⟩|rfl <;> rfl
  · intro t h
    obtain ⟨a,k,g⟩ := List.mem_flatMap.mp h
    obtain ⟨b,e,rfl⟩ := List.mem_map.mp k
    cases u <;> simp [Track.mark] at e
    rcases e with rfl|⟨j,_,rfl⟩ <;> simp [atom] at g <;> subst t <;> trivial
  · intro t h
    obtain ⟨a,k,g⟩ := List.mem_flatMap.mp h
    obtain ⟨b,e,rfl⟩ := List.mem_map.mp k
    simp at e
    rcases e with ⟨j,_,rfl⟩|rfl <;> simp [atom] at g <;> subst t <;> trivial

theorem size (q : Fin n) (u v : Twin.Bank) :
    (symbols q u v).length=u.length+v.length+2 := by
  cases u <;> simp [symbols,Track.mark] <;> omega

theorem loaded {u v : Twin.Bank} (a : Twin.Fit s u) (b : Twin.Fit s v) :
    State p s (layout s.pc u v) (Twin.load s.pc u v) := by
  have h := Twin.active s.pc u v
  refine ⟨⟨_,_,a,b,rfl⟩,format _ _ _,?_,?_⟩
  · rw [flatten _ _ (nonempty s a)]
    exact Track.initial h
  rw [word,flatten _ _ (nonempty s a)]
  exact Forecast.load _ _ h

end Rule30.TrackSpool.Duo.Twins.Path
