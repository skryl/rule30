import Rule30.CompassBellApertureSevenSoundPortTideErase

/-!
Launch qualification follows raw moves. On the first generation
of packets and every later generation, the guarded break tests the
flag exactly, including the first flag.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock shape)
open Queue.Flare.Focus
open Pulse (Word)

variable (p : Plan.Target) (w : Word)

def age (j : Nat) := Path.elapsed (source p w).prog (key p) j
def rules := shape (source p w).prog
def board := Tide.infinite (source p w).prog (key p)
def finite (i : Nat) := Tide.clock (source p w).prog i (key p)

structure Installed (c : Clock) : Prop where
  loaded : c.Loaded (source p w).prog
  starts : c.E=Queue.launch 0 (key p)

theorem ready : Installed p w (board p w) := ⟨Tide.fullLoaded _ _,rfl⟩
theorem prefixReady (i : Nat) : Installed p w (finite p w i) := ⟨Tide.loaded _ _ _,rfl⟩

variable {p w} {c : Clock} {i j n : Nat}

theorem live (h : tape p w j≠[]) : Path.live (source p w).prog (key p) (j+1) := by
  intro k l a
  change (Siren.after (start p w) k).tape=[] at a
  apply h
  rw [tape,show j=k+(j-k) by omega,Siren.add,Siren.freeze a]
  exact a

theorem Installed.atTime (g : Installed p w c) (h : tape p w j≠[]) :
    Chorus.Ticket c (rules p w) j (age p w j) :=
  Chorus.ticket (live h) g.loaded g.starts

theorem Installed.ageAt (g : Installed p w c) (h : tape p w j≠[]) :
    c.E+age p w j=Queue.launch (3*j) (tape p w j) :=
  ((g.atTime h).age g.loaded g.starts).2.1

theorem Installed.earlier (g : Installed p w c) (u : i<j) (h : tape p w j≠[]) :
    age p w i<age p w j :=
  Path.earlier g.loaded g.starts (fun k l=>live h k (by omega)) u

def Detected (c : Clock) (s : List Nat) (i n : Nat) :=
  Chorus.Ticket c s (Tide.command i) n ∧
  Heard (run c.x (c.P*n)) (spot c i n)

theorem turn (g : Installed p w c) (l : Local c i)
    (h : Chorus.Ticket c (rules p w) (Tide.command i) n) :
    ∃b v,tape p w (Tide.command i)=header b++v ∧
      Outcome (run c.x (c.P*n)) (spot c i n) b := by
  obtain ⟨_,a,z⟩ := h.age g.loaded g.starts
  obtain ⟨b,v,y⟩ := form p w i z
  change c.E+n=Queue.launch (address i) (tape p w (Tide.command i)) at a
  rw [y] at a
  exact ⟨b,v,y,l n b v a⟩

theorem exactRead (g : Installed p w c) (l : Local c i) :
    Detected c (rules p w) i n ↔ Active p w i ∧ n=age p w (Tide.command i) := by
  constructor
  · intro h
    obtain ⟨b,v,z,d⟩ := turn g l h.1
    have f := (detect d).mp h.2
    exact ⟨by rw [Active,z,f];rfl,(h.1.1.age g.loaded g.starts).2⟩
  rintro ⟨h,rfl⟩
  obtain ⟨v,z⟩ := signal p w i h
  have t := g.atTime (j:=Tide.command i) (by rw [z];exact List.cons_ne_nil _ _)
  have a := g.ageAt (j:=Tide.command i) (by rw [z];exact List.cons_ne_nil _ _)
  rw [z] at a
  exact ⟨t,(detect (l _ true v a)).mpr rfl⟩

theorem markOf (g : Installed p w c) (l : Tide.Local c i)
    (h : Detected c (rules p w) i n) :
    ∃j,p.prog.size+j<i ∧ p.marked (original p w j) := by
  have a := ((exactRead g l).mp h).1
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt fun u=>idle p w u a)
  obtain ⟨k,d,z⟩ := prior p w m a
  exact ⟨k,by omega,z⟩

def FirstAt (c : Clock) (s : List Nat) (i n : Nat) :=
  Detected c s i n ∧ ∀k m,Detected c s k m → i≤k ∧ n≤m

theorem firstAt (g : Installed p w c) (l : ∀k≤i,Tide.Local c k)
    (h : Active p w i) (d : ∀k<i,¬Active p w k) :
    FirstAt c (rules p w) i (age p w (Tide.command i)) := by
  refine ⟨(exactRead g (l i (Nat.le_refl _))).mpr ⟨h,rfl⟩,?_⟩
  intro k m f
  have a : i≤k := Nat.le_of_not_gt (fun t=>d k t
    (((exactRead g (l k (Nat.le_of_lt t))).mp f).1))
  refine ⟨a,?_⟩
  obtain ⟨t,rfl⟩ := f.1.1.age g.loaded g.starts
  rcases Nat.eq_or_lt_of_le a with rfl|u
  · exact Nat.le_refl _
  exact Nat.le_of_lt (Path.earlier g.loaded g.starts t (by unfold Tide.command;omega))

variable (p w)

theorem detects :
    Chorus.Marked p w ↔ ∃ i n,Detected (board p w) (rules p w) i n := by
  constructor
  · intro h
    obtain ⟨i,f⟩ := (Siren.earliest p w).mp h
    obtain ⟨j,v,_,_,_,_,a⟩ := generated p w f
    have t := firstReceipt p w f a
    exact ⟨receipt p i v,_,(exactRead (ready p w) (Tide.unlimited _ _ _)).mpr ⟨t.1,rfl⟩⟩
  rintro ⟨i,n,u⟩
  obtain ⟨j,_,v⟩ := markOf (ready p w) (Tide.unlimited _ _ _) u
  exact ⟨j,v⟩

theorem detectsFinite :
    Chorus.Marked p w ↔ ∃ i n,FirstAt (finite p w i) (rules p w) i n := by
  constructor
  · intro h
    obtain ⟨i,f⟩ := (Siren.earliest p w).mp h
    obtain ⟨j,v,_,_,_,_,a⟩ := generated p w f
    have t := firstReceipt p w f a
    exact ⟨receipt p i v,_,firstAt (prefixReady p w _) (fun _ u=>Tide.installed _ _ _ u) t.1 t.2⟩
  rintro ⟨i,n,u⟩
  obtain ⟨j,_,v⟩ := markOf (prefixReady p w i) (Tide.installed _ _ _ (Nat.le_refl _)) u.1
  exact ⟨j,v⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
