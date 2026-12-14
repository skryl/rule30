import Rule30.WatchRaySense

/-!
Independent of how long the store has been running, any two different
visits admit a common controller which sends them to different Duet
states. The left controller depends on the shared symbols only.
-/
namespace Rule30.Watched.Control.Motion.Vault.Ray

open FeedRail
open Diagonal.Packets.Ground renaming right → ray

def entry (n : Nat) (b : Bool) (x : Nat) := input n b (walk x n)
def Split (x y n : Nat) (b : Bool) :=
  (∀ u<n, readout x u=readout y u) ∧ entry n b x≠entry n b y

private theorem least {x y t : Nat} (h : ¬∀ u<t,readout x u=readout y u) :
    ∃ n<t, ∃ b,Split x y n b := by
  induction t with
  | zero => exact False.elim (h (by intro u v;omega))
  | succ t ih =>
    by_cases a : ∀ u<t,readout x u=readout y u
    · have d : readout x t≠readout y t := by
        intro e
        apply h
        intro u hu
        by_cases k : u=t
        · rw [k,e]
        exact a u (by omega)
      obtain ⟨b,g⟩ := choose (x:=walk x t) (y:=walk y t) t d
      exact ⟨t,by omega,b,a,g⟩
    obtain ⟨n,u,v⟩ := ih a
    exact ⟨n,by omega,v⟩

theorem separate {s : Slot} {x : Nat} (h : s.pattern.has x) (d start m : Nat)
    (i j : Fin (m+1)) (ne : i≠j) :
    ∃ n<bound d m, ∃ b,Split (data [invert d] x (start+i.val))
      (data [invert d] x (start+j.val)) n b := by
  apply least
  intro e
  apply ne
  apply trace h d start m
  intro u l
  rw [looping,looping,forever,forever,Loop.source,Loop.source,read,read]
  exact e u l

/-- Some two visits agree throughout any requested initial segment,
but can still be separated by the same physical reader. -/
theorem deep {s : Slot} {x : Nat} (h : s.pattern.has x) (d start k : Nat) :
    ∃ i j, i<j ∧ j≤2^k ∧
    let u := data [invert d] x (start+i)
    let v := data [invert d] x (start+j)
    u%2^k=v%2^k ∧ ∃ n<bound d (2^k), ∃ b,Split u v n b := by
  obtain ⟨i,j,l,g,e⟩ := Cascade.duplicate (2^k)
    (fun i => data [invert d] x (start+i)%2^k) (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _))
  exact ⟨i,j,l,g,e,separate h d start (2^k) ⟨i,by omega⟩ ⟨j,by omega⟩
    (fun z => Nat.ne_of_lt l (congrArg Fin.val z))⟩

def prepare (n : Nat) (b : Bool) (p : Rail) (x : Nat) :=
  wire x n (compile (catchBit n b) p)

def scan (n : Nat) (b : Bool) (p : Rail) (x : Nat) :=
  frame (ray (build p x) n) (time (catchBit n b)) (width (catchBit n b))

def out (n : Nat) (b : Bool) (x : Nat) := result (catchBit n b) (walk x n)

theorem transfer (n : Nat) (b : Bool) (p : Rail) (x : Nat) :
    Duet.Holds (out n b x) (entry n b x) ∧
    scan n b (prepare n b p x) x=build p (out n b x) := by
  obtain ⟨a,d⟩ := capture n (walk x n) b
  refine ⟨d,?_⟩
  rw [scan,prepare,across]
  exact depart a p

theorem shared {x y n : Nat} {b : Bool} (e : Split x y n b) (p : Rail) :
    let q := prepare n b p x
    scan n b q x=build p (out n b x) ∧ scan n b q y=build p (out n b y) ∧
    scan n b q x 4=true ∧ scan n b q y 4=true ∧ scan n b q x 36≠scan n b q y 36 := by
  obtain ⟨a,c⟩ := transfer n b p x
  obtain ⟨u,v⟩ := transfer n b p y
  have k : prepare n b p x=prepare n b p y := common e.1 _
  have l := Duet.entry a p
  have r := Duet.entry u p
  dsimp only
  rw [c,k,v,l.1,l.2,r.1,r.2]
  have d : ∀ i j : Bool, position i≠position j →
      Duet.first (position i)=true ∧ Duet.first (position j)=true ∧
      Duet.second (position i)≠Duet.second (position j) := by decide
  exact ⟨rfl,rfl,d _ _ e.2⟩

end Rule30.Watched.Control.Motion.Vault.Ray
