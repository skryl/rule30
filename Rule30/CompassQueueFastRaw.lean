import Rule30.CompassQueueFastRun

/-! A header with raw appendant bits. The list of instruction lengths
is a fixed shape parameter of this reader. No appendant bits are passed
to its commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Fast
open Pulse (Word)
open CTS (Program Config next halted initial)
open Plan (Target)

def raw (p : Program) : Word := (List.ofFn p.rules).flatten

def shape (p : Program) := (List.ofFn p.rules).map List.length

def split : List Nat → Word → List Word
  | [],_ => []
  | k::ks,w => w.take k :: split ks (w.drop k)

theorem recover (v : List Word) : split (v.map List.length) v.flatten=v := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [split,ih]

theorem size (v : List Word) : (v.map List.length).sum=v.flatten.length := by
  simp

def fetchRaw (s : List Nat) (w : Word) (j : Nat) :=
  ((split s w)[j/3%s.length]?).getD []

theorem fetched (p : Program) (j : Nat) :
    fetchRaw (shape p) (raw p) j=p.rules (phase p j) := by
  rw [fetchRaw,shape,raw,recover,List.length_map,List.length_ofFn]
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn];exact Nat.mod_lt _ p.positive),
    List.getElem_ofFn]
  rfl

namespace Clock
variable (c : Clock)

def Loaded (p : Program) := c.table (raw p).length c.x=raw p

theorem rawRead {p : Program} (h : c.Loaded p) (n : Nat) :
    c.table (shape p).sum (c.row n)=raw p := by
  rw [shape,size]
  apply Eq.trans _ h
  unfold table raw
  congr 1
  funext i
  exact Ruler.same (c.fixed n) _ _ (by omega)

def rawWait (s : List Nat) (x : Row) (j : Nat) (b : Bool) (w : Word) :=
  skip j b+2^(limit (j+3) w)*body (if b then fetchRaw s (c.table s.sum x) j else [])

def RawMove (s : List Nat) (x : Row) (t : Nat) :=
  ∃ j b w, c.parse x j (b::w)=true ∧ t=c.rawWait s x j b w

theorem rawDuration {p : Program} (h : c.Loaded p) (n j : Nat) (b : Bool) (w : Word) :
    c.rawWait (shape p) (c.row n) j b w=cost p j b w := by
  rw [rawWait,c.rawRead h,fetched]
  rfl

theorem rawMove {p : Program} (h : c.Loaded p) {n j : Nat} {b : Bool} {w : Word}
    (e : c.E+n=launch j (b::w)) (t : Nat) :
    c.RawMove (shape p) (c.row n) t ↔ t=cost p j b w := by
  constructor
  · rintro ⟨k,a,v,z,rfl⟩
    obtain ⟨rfl,g⟩ := (c.parsed e _ _).mp z
    obtain ⟨rfl,rfl⟩ := List.cons.inj g
    exact c.rawDuration h ..
  rintro rfl
  exact ⟨j,b,w,(c.parsed e ..).mpr ⟨rfl,rfl⟩,(c.rawDuration h ..).symm⟩

theorem rawTransition {p : Program} (h : c.Loaded p) {s : Config p} {n : Nat}
    (a : c.State s n) :
    ((∃ t, c.RawMove (shape p) (c.row n) t) ↔ ¬halted s) ∧
    ∀ t, c.RawMove (shape p) (c.row n) t → 0<t ∧ c.State (next s) (n+t) := by
  obtain ⟨j,u,e⟩ := a
  cases s with
  | mk i w =>
    dsimp only at u e ⊢
    subst i
    cases w with
    | nil =>
      have no (t : Nat) : ¬c.RawMove (shape p) (c.row n) t := by
        rintro ⟨k,b,w,z,_⟩
        have := ((c.parsed e ..).mp z).2
        contradiction
      simp [no,halted]
    | cons b w =>
      refine ⟨⟨fun _ => by simp [halted],fun _ => ⟨_,(c.rawMove h e _).mpr rfl⟩⟩,?_⟩
      intro t z
      rw [(c.rawMove h e _).mp z]
      refine ⟨(crossed ..).1,j+3,?_,?_⟩
      · apply Fin.ext
        exact rotation p j
      rw [←Nat.add_assoc,e,(crossed ..).2]
      cases b <;> simp [next,production]

def RawReport (s : List Nat) (mark : Nat) : Nat → Nat → Prop
  | 0,n => c.Mark s.length mark (c.row n)
  | m+1,n => ∃ t, c.RawMove s (c.row n) t ∧ RawReport s mark m (n+t)

theorem rawMarkedStep {p : Target} (h : c.Loaded p.prog) {s : Config p.prog} {n : Nat}
    (a : c.State s n) (m : Nat) :
    p.marked (iterateSource next s m) ↔
      c.RawReport (shape p.prog) p.mark.val m n := by
  induction m generalizing s n with
  | zero =>
    rw [RawReport,show (shape p.prog).length=p.prog.size by simp [shape]]
    exact c.mark a
  | succ m ih =>
    obtain ⟨u,v⟩ := c.rawTransition h a
    rw [RawReport,iterateSource]
    constructor
    · intro e
      obtain ⟨t,g⟩ := u.mpr (fun f => Queue.silent (p:=p) f (m+1) e)
      exact ⟨t,g,(ih (v t g).2).mp e⟩
    rintro ⟨t,g,z⟩
    exact (ih (v t g).2).mpr z

theorem rawObserver {p : Target} (h : c.Loaded p.prog) {w : Word} (e : c.E=launch 0 w) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ m, c.RawReport (shape p.prog) p.mark.val m 0 :=
  exists_congr fun m => c.rawMarkedStep h (c.start e) m

end Clock
end Rule30.Rotor.Front.Pair.Compass.Queue.Fast
