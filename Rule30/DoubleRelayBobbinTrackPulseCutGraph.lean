import Rule30.DoubleRelayBobbinTrackPulseCutFrame

/-! Directed walks in the eight-tick window graph.
Removing sources costs one position at the start of a walk.
Removing sinks costs one at the end. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseCut
open ForwardLoom.B75.Pulse
set_option Elab.async false
attribute [local irreducible] reach

abbrev Graph := List (Nat × List Nat)

def label (n v : Nat) := (v,reach n v 8)

def trim (front : Bool) (g : Graph) : Graph :=
  if front then
    let targets := Std.HashSet.ofList (g.flatMap Prod.snd)
    g.filter (fun v => targets.contains v.1)
  else
    let sources := Std.HashSet.ofList (g.map Prod.fst)
    g.filter (fun v => v.2.any sources.contains)

def cut (front : Bool) (g : Graph) : Nat → Graph
  | 0 => g
  | k+1 => trim front (cut front g k)

def snapshot (x : Row) (j : Nat) := run x (8*j)
def visit (x : Row) (n i : Nat) := view n (snapshot x i)
def path (x : Row) (n start len : Nat) (g : Graph) :=
  ∀i,start≤i → i<start+len → label n (visit x n i) ∈ g

variable {x : Row} {n start len : Nat} {g : Graph}

theorem follows (h : Ready x) (n i : Nat) :
    visit x n (i+1) ∈ reach n (visit x n i) 8 := by
  unfold visit snapshot
  rw [Nat.mul_succ,run_add]
  exact edge (h.laps i) n 8 (Nat.le_refl _)

theorem headDrop (h : Ready x) (w : path x n start (len+1) g) :
    path x n (start+1) len (trim true g) := by
  intro i l r
  rw [trim,if_pos rfl,List.mem_filter]
  refine ⟨w i (by omega) (by omega),?_⟩
  rw [Std.HashSet.contains_ofList,List.contains_iff_mem]
  refine List.mem_flatMap.mpr ⟨_,w (i-1) (by omega) (by omega),?_⟩
  have a := follows h n (i-1)
  rw [Nat.sub_add_cancel (by omega)] at a
  exact a

theorem tailDrop (h : Ready x) (w : path x n start (len+1) g) :
    path x n start len (trim false g) := by
  intro i l r
  rw [trim,if_neg (by decide),List.mem_filter]
  refine ⟨w i l (by omega),List.any_eq_true.mpr ⟨_,follows h n i,?_⟩⟩
  rw [Std.HashSet.contains_ofList,List.contains_iff_mem]
  exact List.mem_map.mpr ⟨_,w (i+1) (by omega) (by omega),rfl⟩

theorem front (h : Ready x) (k : Nat) (w : path x n start (len+k) g) :
    path x n (start+k) len (cut true g k) := by
  induction k generalizing len with
  | zero => exact w
  | succ k ih =>
    rw [cut,Nat.add_succ]
    apply headDrop h
    apply ih
    rw [show len+1+k=len+(k+1) by omega]
    exact w

theorem back (h : Ready x) (k : Nat) (w : path x n start (len+k) g) :
    path x n start len (cut false g k) := by
  induction k generalizing len with
  | zero => exact w
  | succ k ih =>
    rw [cut]
    apply tailDrop h
    apply ih
    rw [show len+1+k=len+(k+1) by omega]
    exact w

abbrev Plan := List (Nat × Nat)

def cost : Plan → Nat
  | [] => 0
  | (a,b)::ks => a+b+cost ks

def reduce (n : Nat) (w : List Nat) : Plan → List Nat
  | [] => w
  | (a,b)::ks =>
    let g := cut false (cut true (w.map (label n)) a) b
    reduce (n+1) (grow n (g.map Prod.fst)) ks

theorem keep (h : Ready x) (ks : Plan) (w : List Nat)
    (vw : ∀i,start≤i → i≤start+cost ks → visit x n i ∈ w) :
    reduce n w ks ≠ [] := by
  induction ks generalizing start w n with
  | nil =>
    have a := vw start (Nat.le_refl _) (by omega)
    exact List.ne_nil_of_mem a
  | cons k ks ih =>
    obtain ⟨a,b⟩ := k
    rw [cost] at vw
    have z : path x n start (cost ks+1+b+a) (w.map (label n)) := by
      intro i l r
      exact List.mem_map.mpr ⟨_,vw i l (by omega),rfl⟩
    have d := back h b (front h a z)
    rw [reduce]
    apply ih (start:=start+a)
    intro i l r
    apply lift
    exact List.mem_map.mpr ⟨_,d i l (by omega),rfl⟩

theorem forced (h : Ready x) (ks : Plan) (empty : reduce 5 begin ks = [])
    (j : Nat) : ∃i,j≤i ∧ i≤j+cost ks ∧ high x i := by
  apply Classical.byContradiction
  intro neg
  refine keep (n:=5) (start:=j) h ks begin (fun i l r => ?_) empty
  exact PulseCut.start (h.laps i) (fun v => neg ⟨i,l,r,v⟩)

end Rule30.DoubleRelay.Bobbin.Track.PulseCut
