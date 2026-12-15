import Rule30.CompassQueueBinary

/-! The binary observer uses a header starting exactly at
the first fixed cell. Even a unit-stride clock can therefore
read a nonzero appendant from the evolving row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Binary
open Pulse (Word)
open CTS (Program Config initial next halted)
open Plan (Target)
open Fast (Clock shape raw fetchRaw)

variable (c : Clock)

def table (m : Nat) (x : Row) : Word :=
  List.ofFn fun i : Fin m => x (c.d+↑i.val)
def Loaded (p : Program) := table c (raw p).length c.x=raw p

theorem read {p : Program} (h : Loaded c p) (n : Nat) :
    table c (shape p).sum (c.row n)=raw p := by
  rw [shape,Fast.size]
  apply Eq.trans _ h
  unfold table
  congr 1
  funext i
  exact c.fixed _ _ (by omega)

def parse (m : Nat) (x : Row) (k : Nat) (v : Word) := c.check x (age k v) (bits c m k v)
def wait (s : List Nat) (x : Row) (k : Nat) (b : Bool) (w : Word) :=
  pop k b+2^(k+1+w.length)*2*body (if b then fetchRaw s (table c s.sum x) (3*k) else [])
def Move (s : List Nat) (x : Row) (t : Nat) :=
  ∃ k b w, parse c s.sum x k (b::w)=true ∧ t=wait c s x k b w
def Mark (s : List Nat) (mark : Nat) (x : Row) :=
  ∃ k w, k%s.length=mark ∧ parse c s.sum x k (true::w)=true
def State {p : Program} (s : Config p) (n : Nat) :=
  ∃ k, s.phase=phase p (3*k) ∧ c.E+n=age k s.tape ∧
    s.tape.length≤capacity c (raw p).length k

theorem parsed {m n j : Nat} {u : Word} (e : c.E+n=age j u) (l : u.length≤capacity c m j)
    (k : Nat) (v : Word) : parse c m (c.row n) k v=true ↔ j=k ∧ v=u := by
  rw [parse,c.test,e,compare l]

theorem contrast {n m k : Nat} {w : Word}
    (h : c.E+n=age k (true::w)) (g : c.E+m=age k (false::w)) :
    Rightmost (c.row n) (c.row m) (c.tap (k+1)) := by
  have a : age k (true::w)=age k (false::w)+2^(k+1) := by
    rw [age,age,Nat.pow_succ,←Nat.mul_add,body,body]
    congr 1
    simp [Bool.toNat]
    omega
  rw [a] at h
  rw [show n=m+2^(k+1) by omega]
  exact c.front m _

theorem start {p : Program} {w : Word} (e : c.E=age 0 w) :
    State c (initial p w) 0 := by
  refine ⟨0,?_,e,room e _⟩
  apply Fin.ext
  simp [initial,phase]

theorem duration {p : Program} (h : Loaded c p) (n k : Nat) (b : Bool) (w : Word) :
    wait c (shape p) (c.row n) k b w=cost p k b w := by
  rw [wait,read c h,Fast.fetched]
  rfl

theorem rawMove {p : Program} (h : Loaded c p) {n k : Nat} {b : Bool} {w : Word}
    (e : c.E+n=age k (b::w)) (l : (b::w).length≤capacity c (raw p).length k) (t : Nat) :
    Move c (shape p) (c.row n) t ↔ t=cost p k b w := by
  have a : (shape p).sum=(raw p).length := Fast.size _
  constructor
  · rintro ⟨j,f,v,z,rfl⟩
    rw [a] at z
    obtain ⟨rfl,g⟩ := (parsed c e l _ _).mp z
    obtain ⟨rfl,rfl⟩ := List.cons.inj g
    exact duration c h ..
  rintro rfl
  exact ⟨k,b,w,by rw [a];exact (parsed c e l ..).mpr ⟨rfl,rfl⟩,(duration c h ..).symm⟩

theorem transition {p : Program} (h : Loaded c p) {s : Config p} {n : Nat}
    (a : State c s n) :
    ((∃ t, Move c (shape p) (c.row n) t) ↔ ¬halted s) ∧
    ∀ t, Move c (shape p) (c.row n) t → 0<t ∧ State c (next s) (n+t) := by
  obtain ⟨k,u,e,l⟩ := a
  cases s with
  | mk i w =>
    dsimp only at u e l ⊢
    subst i
    cases w with
    | nil =>
      have no (t : Nat) : ¬Move c (shape p) (c.row n) t := by
        rintro ⟨j,b,w,z,_⟩
        rw [show (shape p).sum=(raw p).length from Fast.size _] at z
        have := ((parsed c e l ..).mp z).2
        contradiction
      simp [no,halted]
    | cons b w =>
      refine ⟨⟨fun _ => by simp [halted],fun _ => ⟨_,(rawMove c h e l _).mpr rfl⟩⟩,?_⟩
      intro t z
      rw [(rawMove c h e l _).mp z]
      refine ⟨(crossed ..).1,k+1,?_,?_,?_⟩
      · apply Fin.ext
        rw [show 3*(k+1)=3*k+3 by omega]
        exact rotation p (3*k)
      · rw [←Nat.add_assoc,e,(crossed ..).2]
        cases b <;> simp [next,emit,production]
      have y := step p k b w l
      cases b <;> simpa [next,emit,production] using y

theorem marked {p : Target} {s : Config p.prog} {n : Nat} (a : State c s n) :
    p.marked s ↔ Mark c (shape p.prog) p.mark.val (c.row n) := by
  obtain ⟨k,g,e,l⟩ := a
  rw [Target.marked,g,Mark,show (shape p.prog).length=p.prog.size by simp [shape],
    show (shape p.prog).sum=(raw p.prog).length from Fast.size _]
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
      exact ⟨k,r,eq.symm.trans (congrArg Fin.val v),(parsed c e l ..).mpr ⟨rfl,z.symm⟩⟩
  rintro ⟨j,w,v,u⟩
  obtain ⟨rfl,z⟩ := (parsed c e l ..).mp u
  exact ⟨Fin.ext (eq.trans v),by rw [←z];rfl⟩
def Report (s : List Nat) (mark : Nat) : Nat → Nat → Prop
  | 0,n => Mark c s mark (c.row n)
  | m+1,n => ∃ t, Move c s (c.row n) t ∧ Report s mark m (n+t)

theorem markedStep {p : Target} (h : Loaded c p.prog) {s : Config p.prog} {n : Nat}
    (a : State c s n) (m : Nat) :
    p.marked (iterateSource next s m) ↔ Report c (shape p.prog) p.mark.val m n := by
  induction m generalizing s n with
  | zero =>
    rw [Report]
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

theorem observer {p : Target} (h : Loaded c p.prog) {w : Word} (e : c.E=age 0 w) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ m, Report c (shape p.prog) p.mark.val m 0 :=
  exists_congr fun m => markedStep c h (start c e) m

end Rule30.Rotor.Front.Pair.Compass.Queue.Binary
