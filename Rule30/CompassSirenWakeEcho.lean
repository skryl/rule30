import Rule30.CompassSirenWakeTrain
import Rule30.CompassQueueEchoRun

/-!
Echo can authenticate the launches using just the outgoing pulses
and the fixed program header. Below −2 feed it the missing highs,
in order along the two adjacent westbound paths. This replacement
need not preserve any bit after the first missing high. No launch
date, address or initial tape is an input to the interpreter.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren.Wake

open Ruler (frame)
open Pulse (Word)
open Queue (panel budget)
open Queue.Echo (Trace compareAt Later Contacts Read Tail Route Command entry)

def wire (x : Row) : Row := fun i =>
  if i< -2 then !pulse x (-2-i).toNat else x i

def feed (L : Trace) : Trace := fun t => wire (L t)

variable {p : CTS.Program} {x : Row} {j : Nat} {w : Word} {L M : Trace}

theorem preserves (h : (panel p).touch x j) : (panel p).touch (wire x) j := by
  have f := streak h
  have e : -2-(↑((panel p).distance j):Int)=(panel p).tap j := ((panel p).geometry _).2.1
  have l := ((panel p).geometry j).1
  have r : (panel p).source= -2 := rfl
  refine ⟨((panel p).blank ..).mpr ⟨?_,?_⟩,?_⟩
  · rw [wire,if_neg (by omega)]
    exact (((panel p).blank ..).mp h.1).1
  · intro i lo hi
    rw [wire,if_pos (by omega),f.2 _ (by omega)]
    rfl
  rw [wire,if_pos (by omega),show (-2-(panel p).tap j).toNat=(panel p).distance j by omega,f.1]
  rfl

private theorem land (h : Queue.Echo.Launch p L 0 j w) (s : Nat) :
    ∃ k, (panel p).touch (L s) k := by
  obtain ⟨k,n,g⟩ := Ruler.decompose (Queue.launch j w+s) (Nat.add_pos_left (Queue.range ..).1 _)
  refine ⟨k,?_⟩
  rw [←Nat.zero_add s,h,g]
  exact (panel p).tagged ..

def Agree (L M : Trace) := ∀ s t b, compareAt L s t b ↔ compareAt M s t b

theorem same (h : Queue.Echo.Launch p L 0 j w) : Agree (feed L) L := by
  intro s t b
  obtain ⟨_,u⟩ := land h s
  obtain ⟨_,v⟩ := land h t
  have e := Queue.Echo.order u v
  have a := Queue.Echo.order (preserves u) (preserves v)
  exact ⟨fun f => (Queue.Echo.Scan.unique a f) ▸ e,fun f => (Queue.Echo.Scan.unique e f) ▸ a⟩

private theorem read (h : Agree L M) (s b z) : Read L s b z ↔ Read M s b z := by
  have k (s a u : Nat) : Later L s a u ↔ Later M s a u := by simp only [Later,h _ _ _]
  have c : Contacts L s z ↔ Contacts M s z := by
    exact ⟨fun g => ⟨(k ..).mp g.1,(k ..).mp g.2,(k ..).mp g.3,(k ..).mp g.4⟩,
      fun g => ⟨(k ..).mpr g.1,(k ..).mpr g.2,(k ..).mpr g.3,(k ..).mpr g.4⟩⟩
  rcases b with _|(_|_) <;> simp only [Read,c,h _ _ _]

private theorem tail (h : Agree L M) {s l r : Nat} (v : Tail L s l r) : Tail M s l r := by
  induction v with
  | stop a => exact .stop ((read h ..).mp a)
  | more a _ ih => exact .more ((read h ..).mp a) ih

private theorem route (h : Agree L M) (s k t : Nat) : Route L s k t ↔ Route M s k t := by
  have v : Agree M L := fun a b c => (h a b c).symm
  have f (i j) : Tail L s i j ↔ Tail M s i j := ⟨tail h,tail v⟩
  simp only [Route,f]

theorem header (x : Row) (d : Nat) : Tally.stored d 1 (wire x)=Tally.stored d 1 x := by
  unfold Tally.stored
  congr 1
  funext i
  exact Ruler.same (a:=0) (fun k h => by rw [wire,if_neg (by omega)]) _ _ (by omega)

theorem command (h : Queue.Echo.Launch p L 0 j w) (size d s i b t) :
    Command size d (feed L) s i b t ↔ Command size d L s i b t := by
  have e : entry size d i (feed L s) b=entry size d i (L s) b := by
    rw [feed,entry,entry,Queue.read,Queue.read,header]
  simp only [Command,e,read (same h),route (same h)]

private theorem installed (p : CTS.Program) (j : Nat) (w : Word) :
    Queue.Echo.Launch p (Queue.Echo.rows (Queue.data p).length (Queue.install p j w)) 0 j w := by
  intro t
  rw [Nat.zero_add]
  exact (panel p).clock (Queue.launch j w) t

variable {c : CTS.Config p}

private theorem visitStep (s : Queue.State c x) (a : Nat) :
    Queue.Event p.size (Queue.data p).length x false a ↔
      ∃ b, Command p.size (Queue.data p).length
        (feed (Queue.Echo.rows (Queue.data p).length x)) 0 c.phase.val b a := by
  obtain ⟨j,e,rfl⟩ := s
  rw [e]
  cases c with
  | mk i w =>
    dsimp only
    simp only [command (installed p j w)]
    cases w with
    | nil =>
      constructor
      · exact fun g => by have := ((Queue.last ..).mp g).1;contradiction
      rintro ⟨b,z,r,_⟩
      have := ((installed p j []).exact.mp r).1
      contradiction
    | cons b w =>
      rw [Queue.step]
      simp only [Queue.Echo.Launch.command (installed p j (b::w)),Nat.zero_add]
      simp

/-- Read-only launch authentication by the outgoing fronts. -/
def Drive (size d : Nat) : Nat → Row → Nat → Nat → Prop
  | _,_,0,t => t=0
  | i,u,m+1,t =>
    ∃ a b v, Command size d (feed (Queue.Echo.rows d u)) 0 i b a ∧
      Drive size d ((i+1)%size) (frame u (budget d a)) m v ∧ t=budget d a+v

theorem authentic (s : Queue.State c x) (m t : Nat) :
    Drive p.size (Queue.data p).length c.phase.val x m t ↔ Visit p x m t := by
  induction m generalizing c x t with
  | zero => rfl
  | succ m ih =>
    let d := (Queue.data p).length
    have clk (a : Nat) : Queue.ticks d x a=budget d a := by
      rw [Queue.ticks,(Queue.fixedClock s).1];rfl
    have next (a : Nat) (g : Queue.Event p.size d x false a) :
        Drive p.size d ((c.phase.val+1)%p.size) (frame x (budget d a)) m =
          Visit p (frame x (budget d a)) m := by
      have u := (Queue.guarded s g).2
      rw [clk] at u
      have e : (CTS.next c).phase.val=(c.phase.val+1)%p.size := by
        obtain ⟨j,_,rfl⟩ := s
        cases c with
        | mk i w =>
          cases w with
          | nil =>
            have := ((Queue.last ..).mp g).1
            contradiction
          | cons b w => rfl
      rw [←e]
      funext v
      exact propext (ih u v)
    rw [Drive,Visit]
    constructor
    · rintro ⟨a,b,v,h,u,e⟩
      have g := (visitStep s a).mpr ⟨b,h⟩
      rw [next a g] at u
      exact ⟨a,v,g,by rw [clk];exact u,by rw [clk];exact e⟩
    rintro ⟨a,v,g,u,e⟩
    obtain ⟨b,h⟩ := (visitStep s a).mp g
    rw [clk] at u e
    exact ⟨a,b,v,h,by rw [next a g];exact u,e⟩

end Rule30.Rotor.Front.Pair.Compass.Siren.Wake
