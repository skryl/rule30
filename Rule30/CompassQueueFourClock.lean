import Rule30.CompassQueueFour

/-! The shorter tape representation works with every Fast clock
and every raw program. A command reads the same moving band for
the phase, the tape and the actual appendant data. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Four
open Pulse (Word)
open CTS (Program Config initial next halted)
open Plan (Target)
open Fast (Clock shape fetchRaw)

variable (c : Clock)

def parse (x : Row) (k : Nat) (v : Word) := c.check x (age k v) (bits k v)
def wait (s : List Nat) (x : Row) (k : Nat) (b : Bool) (w : Word) :=
  pop k b+4^(k+1+w.length)*body (if b then fetchRaw s (c.table s.sum x) (3*k) else [])
def Move (s : List Nat) (x : Row) (t : Nat) :=
  ∃ k b w, parse c x k (b::w)=true ∧ t=wait c s x k b w
def Mark (size mark : Nat) (x : Row) :=
  ∃ k w, k%size=mark ∧ parse c x k (true::w)=true
def State {p : Program} (s : Config p) (n : Nat) :=
  ∃ k, s.phase=phase p (3*k) ∧ c.E+n=age k s.tape

theorem parsed {n j : Nat} {u : Word} (e : c.E+n=age j u) (k : Nat) (v : Word) :
    parse c (c.row n) k v=true ↔ j=k ∧ v=u := by
  rw [parse,c.test,e,compare]

theorem contrast {n m k : Nat} {w : Word}
    (h : c.E+n=age k (true::w)) (g : c.E+m=age k (false::w)) :
    Rightmost (c.row n) (c.row m) (c.tap (2*k)) := by
  have a : age k (true::w)=age k (false::w)+2^(2*k) := by
    rw [age,age,Nat.pow_mul,show 2^2=4 by decide,←Nat.mul_succ,body,body]
    congr 1
    simp [Bool.toNat]
    omega
  rw [a] at h
  rw [show n=m+2^(2*k) by omega]
  exact c.front m _

theorem start {p : Program} {w : Word} (e : c.E=age 0 w) :
    State c (initial p w) 0 := by
  refine ⟨0,?_,e⟩
  apply Fin.ext
  simp [initial,phase]

theorem duration {p : Program} (h : c.Loaded p) (n k : Nat) (b : Bool) (w : Word) :
    wait c (shape p) (c.row n) k b w=cost p k b w := by
  rw [wait,c.rawRead h,Fast.fetched]
  rfl

theorem rawMove {p : Program} (h : c.Loaded p) {n k : Nat} {b : Bool} {w : Word}
    (e : c.E+n=age k (b::w)) (t : Nat) :
    Move c (shape p) (c.row n) t ↔ t=cost p k b w := by
  constructor
  · rintro ⟨j,a,v,z,rfl⟩
    obtain ⟨rfl,g⟩ := (parsed c e _ _).mp z
    obtain ⟨rfl,rfl⟩ := List.cons.inj g
    exact duration c h ..
  rintro rfl
  exact ⟨k,b,w,(parsed c e ..).mpr ⟨rfl,rfl⟩,(duration c h ..).symm⟩

theorem transition {p : Program} (h : c.Loaded p) {s : Config p} {n : Nat}
    (a : State c s n) :
    ((∃ t, Move c (shape p) (c.row n) t) ↔ ¬halted s) ∧
    ∀ t, Move c (shape p) (c.row n) t → 0<t ∧ State c (next s) (n+t) := by
  obtain ⟨k,u,e⟩ := a
  cases s with
  | mk i w =>
    dsimp only at u e ⊢
    subst i
    cases w with
    | nil =>
      have no (t : Nat) : ¬Move c (shape p) (c.row n) t := by
        rintro ⟨j,b,w,z,_⟩
        have := ((parsed c e ..).mp z).2
        contradiction
      simp [no,halted]
    | cons b w =>
      refine ⟨⟨fun _ => by simp [halted],fun _ => ⟨_,(rawMove c h e _).mpr rfl⟩⟩,?_⟩
      intro t z
      rw [(rawMove c h e _).mp z]
      refine ⟨(crossed ..).1,k+1,?_,?_⟩
      · apply Fin.ext
        rw [show 3*(k+1)=3*k+3 by omega]
        exact rotation p (3*k)
      rw [←Nat.add_assoc,e,(crossed ..).2]
      cases b <;> simp [next,emit,production]

theorem marked {p : Target} {s : Config p.prog} {n : Nat} (a : State c s n) :
    p.marked s ↔ Mark c p.prog.size p.mark.val (c.row n) := by
  obtain ⟨k,g,e⟩ := a
  rw [Target.marked,g]
  have eq : (phase p.prog (3*k)).val=k%p.prog.size := by
    unfold phase
    simp
  constructor
  · rintro ⟨v,w⟩
    cases z : s.tape with
    | nil => rw [z] at w;contradiction
    | cons b r =>
      rw [z,List.head?_cons] at w
      have u := Option.some.inj w
      subst b
      exact ⟨k,r,eq.symm.trans (congrArg Fin.val v),(parsed c e ..).mpr ⟨rfl,z.symm⟩⟩
  rintro ⟨j,w,v,u⟩
  obtain ⟨rfl,z⟩ := (parsed c e ..).mp u
  exact ⟨Fin.ext (eq.trans v),by rw [←z];rfl⟩

def Report (s : List Nat) (mark : Nat) : Nat → Nat → Prop
  | 0,n => Mark c s.length mark (c.row n)
  | m+1,n => ∃ t, Move c s (c.row n) t ∧ Report s mark m (n+t)

theorem markedStep {p : Target} (h : c.Loaded p.prog) {s : Config p.prog} {n : Nat}
    (a : State c s n) (m : Nat) :
    p.marked (iterateSource next s m) ↔ Report c (shape p.prog) p.mark.val m n := by
  induction m generalizing s n with
  | zero =>
    rw [Report,show (shape p.prog).length=p.prog.size by simp [shape]]
    exact marked c a
  | succ m ih =>
    obtain ⟨u,v⟩ := transition c h a
    rw [Report,iterateSource]
    constructor
    · intro e
      obtain ⟨t,g⟩ := u.mpr (fun f => Queue.silent (p:=p) f (m+1) e)
      exact ⟨t,g,(ih (v t g).2).mp e⟩
    rintro ⟨t,g,z⟩
    exact (ih (v t g).2).mpr z

theorem observer {p : Target} (h : c.Loaded p.prog) {w : Word} (e : c.E=age 0 w) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ m, Report c (shape p.prog) p.mark.val m 0 :=
  exists_congr fun m => markedStep c h (start c e) m

end Rule30.Rotor.Front.Pair.Compass.Queue.Four
