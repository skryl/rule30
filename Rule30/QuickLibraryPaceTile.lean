import Rule30.QuickLibraryBraidStrip

/-!
A strip carrying data, delays and a finish line. All five tile types
expose the same two rays at every phase while they await the reader.
-/
namespace Rule30.Quick.Seven.Library.Braid.Pace
open Packet Plan.Packed
set_option exponentiation.threshold 300

inductive Tile where
  | data (d : Record)
  | delay
  | merge
  | cue
  | cell (b : Bool)

def Tile.width : Tile → Nat
  | .data _ => 274
  | .delay => 198
  | .merge => 116
  | .cue => 48
  | .cell _ => 96

def Tile.init : Tile → Nat
  | .data d => initial d
  | .delay => 0x252594b652d96525949652d94b6594b6594b65949652d94b65
  | .merge => 0x949652594b6594b6594b652d94b65
  | .cue => 0x94b652d94b65
  | .cell b => 0x949652d94b6594b652d94b65 ||| (if b then 2^85 else 0)

def Tile.view (u : Tile) (p : Nat) :=
  evolve (join 1 u.width u.init (launch false)) (p%12) % 2^u.width

theorem Tile.init_eq (u : Tile) : u.view 0=u.init := by
  cases u with
  | data d => exact first d
  | cell b => cases b <;> decide +kernel
  | _ => decide +kernel

theorem Tile.view_mod (u : Tile) {p q : Nat} (h : p%12=q%12) : u.view p=u.view q := by
  unfold view
  rw [h]

private theorem clock (u : Tile) : ∀ p : Fin 12,
    u.view p.val % 4=edge p.val ∧
    update 1 (join 1 u.width (u.view p.val) (edge p.val)) % 2^u.width=u.view (p.val+1) := by
  cases u with
  | data d => exact fun p => period d p.val
  | cell b => cases b <;> decide +kernel
  | _ => decide +kernel

theorem Tile.periodic (u : Tile) (p : Nat) :
    u.view p % 4=edge p ∧
    update 1 (join 1 u.width (u.view p) (edge p)) % 2^u.width=u.view (p+1) := by
  rw [u.view_mod (p:=p) (q:=p%12) (by omega), edge_mod (p:=p) (q:=p%12) (by omega),
    u.view_mod (p:=p+1) (q:=p%12+1) (by omega)]
  exact clock u ⟨p%12,by omega⟩

def span : List Tile → Nat
  | [] => 0
  | u::s => u.width+span s

def Bed (x : Row) (j : Int) (p : Nat) : List Tile → Prop
  | [] => True
  | u::s => Has x (j-↑u.width) u.width (u.view p) ∧ Bed x (j-↑u.width) p s

variable {x : Row} {j : Int} {p q t n : Nat} {u : Tile} {s : List Tile}

theorem Tile.lower (h : Has x j u.width (u.view p)) : Has x j 2 (edge p) :=
  Trace.read h (by cases u <;> simp [width]) (u.periodic p).1

theorem Tile.slide (h : Has x j u.width (u.view p)) (g : Has x (j+↑u.width) 2 (edge p)) :
    Has (step x) (j+1) u.width (u.view (p+1)) :=
  Trace.read ((h.append g).after 1 (m:=u.width) (by omega))
    (Nat.le_refl _) (u.periodic p).2

theorem Bed.head (h : Bed x j p (u::s)) : Has x (j-↑u.width) u.width (u.view p) :=
  by rw [Bed] at h;exact h.1

theorem Bed.tail (h : Bed x j p (u::s)) : Bed x (j-↑u.width) p s := by
  rw [Bed] at h
  exact h.2

theorem Bed.phase (h : Bed x j p s) (eq : p%12=q%12) : Bed x j q s := by
  induction s generalizing j with
  | nil => trivial
  | cons v s ih =>
    rw [Bed,v.view_mod eq.symm]
    exact ⟨h.head, ih h.tail⟩

theorem Bed.step (h : Bed x j p s) (g : Has x j 2 (edge p)) :
    Bed (Rule30.step x) (j+1) (p+1) s := by
  induction s generalizing j with
  | nil => trivial
  | cons v s ih =>
    rw [Bed, show j+1-↑v.width=j-↑v.width+1 by omega]
    exact ⟨Tile.slide h.head (by rwa [Int.sub_add_cancel]), ih h.tail (Tile.lower h.head)⟩

theorem Bed.after (h : Bed x j p s) (g : Guard x j p t) :
    Bed (run x t) (j+↑t) (p+t) s := by
  induction t with
  | zero => simpa [run] using h
  | succ t ih =>
    rw [run,show j+↑(t+1:Nat)=j+↑t+1 by omega,show p+(t+1)=p+t+1 by omega]
    exact (ih (fun i hi => g _ (by omega))).step (g t (by omega))

theorem Bed.guard (h : Bed x j p s) (g : Guard x j p t) :
    Guard x (j-↑(span s)) p t := by
  induction s generalizing j with
  | nil => simpa [span] using g
  | cons v s ih =>
    rw [span,show j-↑(v.width+span s:Nat)=j-↑v.width-↑(span s) by omega]
    apply ih h.tail
    intro i hi
    rw [show j-↑v.width+↑i=j+↑i-↑v.width by omega]
    exact Tile.lower (h.after (t:=i) (fun k hk => g _ (by omega))).head

theorem guard_prefix (h : Guard x j p t) (le : n≤t) : Guard x j p n :=
  fun i hi => h i (by omega)

def track (n : Nat) := List.replicate n Tile.cue

theorem track_cons (n : Nat) : track (n+1)=Tile.cue::track n := by
  rw [track,track,List.replicate_succ]

theorem track_width (n : Nat) : span (track n)=48*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [track_cons,span,ih,Tile.width];omega

end Rule30.Quick.Seven.Library.Braid.Pace
