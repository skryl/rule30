import Rule30.HiddenTilePineAlarm

/-! A finite installation with two fixed periodic tails. Only the
initial selector is supplied. All later selectors develop during
the run. -/
namespace Rule30.HiddenTile.Pine
open Restart (under Past base Bits)
open Difference.Pivot (detector Outcome)
open Difference.Pivot.Port (port center contact extent)

variable {x y : Row} {s b c : Bool} {j h : Int} {as es : List Job} {n : Nat}

theorem beforePut (d : Bool) (g : Past y h) (l : h≤j-1) :
    Past (put j d y) (h-4) := by
  intro i hi
  rw [put,if_pos (by omega)]
  exact g.underneath l (fun _ => d.toNat) 1 i hi

theorem beforeLay (n : Nat) (g : Past y h) (l : h≤j-↑n) :
    Past (lay j n y) (h-4*↑n) := by
  induction n generalizing h y with
  | zero =>
    rw [lay,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact g
  | succ n ih =>
    rw [lay,show h-4*↑(n+1)=h-4-4*↑n by omega]
    exact ih (beforePut _ g (by omega)) (by omega)

theorem beforeLift (g : Past y h) (l : h≤j-5492) :
    Past (lift j c y) (h-4*5492) := by
  rw [lift,show h-4*5492=h-4*↑(5491:Nat)-4 by omega]
  exact beforePut _ (beforeLay _ g (by omega)) (by omega)

theorem beforePrepare (g : Past y h) (l : h≤j-7156) :
    Past (prepare j c b y) (h-4*9815) := by
  have q : Past (Fir.tail (j-7157) y) (h-4*2) := by
    intro i hi
    rw [Fir.tail,if_pos (by omega)]
    exact g.underneath (j:=j-7157+1) (by omega) (fun _ => 1) 2 i hi
  have p : Past (template b (j-7157) y) (h-4*4323) := by
    intro i hi
    rw [template,if_pos (by omega)]
    exact q.underneath (j:=j-7157) (by omega) clock 4321 i (by omega)
  rw [prepare,show h-4*9815=h-4*4323-4*5492 by omega]
  exact beforeLift p (by omega)

theorem beforeLine (g : Past y h) (l : h≤atSite j es.length) :
    Past (line j es y) (h-4*↑(elapsed es.length)) := by
  induction es generalizing j with
  | nil =>
    simpa only [line,List.length_nil,elapsed,Nat.mul_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
      using g
  | cons e es ih =>
    rw [List.length_cons,atSite_succ] at l
    rw [line,List.length_cons,elapsed_succ,
      show h-4*↑(9815+elapsed es.length)=h-4*↑(elapsed es.length)-4*9815 by omega]
    exact beforePrepare (ih l) (by unfold atSite at l;omega)

def sizeOf (k : Nat) := extent (width k) (elapsed k)
def send (s : Bool) (es : List Job) : Row := fun i =>
  if i<start es.length then line (start es.length) es (deck (width es.length)) i else s

theorem exterior (s : Bool) (es : List Job) :
    Past (send s es) (base (sizeOf es.length)) := by
  have q := Difference.Pivot.Port.lower false true (width es.length)
  have u : start es.length=anchor (width es.length) es.length := rfl
  have w := beforeLine (es:=es) (j:=start es.length) q (by
    rw [u,endAt]
    unfold base port center;omega)
  have e : base (sizeOf es.length)=base (extent (width es.length) 0)-4*↑(elapsed es.length) := by
    unfold base sizeOf extent contact;omega
  intro i hi
  rw [send,if_pos (by unfold base at hi;unfold start port center;omega)]
  rw [e] at hi
  exact w _ hi

def jobs : Bits → List Job
  | c::b::rest => (c,b)::jobs rest
  | _ => []

def pack : List Job → Bits
  | [] => []
  | e::es => e.1::e.2::pack es

def board (w : Bits) := send (w.head?.getD false) (jobs w.tail)
def code := Restart.install (fun w => sizeOf (jobs w.tail).length)
  (fun w => start (jobs w.tail).length+1) board
def load (s : Bool) (es : List Job) := code.row (s::pack es)

theorem unpack (es : List Job) : jobs (pack es)=es := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [pack,jobs,ih]

theorem initial (s : Bool) (es : List Job) :
    State (load s es) (start es.length) s es (deck (width es.length)) := by
  have g := Restart.installed (size:=fun w => sizeOf (jobs w.tail).length)
    (endAt:=fun w => start (jobs w.tail).length+1) (row:=board) (w:=s::pack es)
    (exterior _ _)
  change ∀ i,i<start (jobs (pack es)).length+1 →
    load s es i=send s (jobs (pack es)) i at g
  rw [unpack] at g
  constructor
  · rw [g _ (by omega),send,if_neg (by omega)]
  intro i hi
  rw [g _ (by omega),send,if_pos hi]

theorem above (s : Bool) (es : List Job) (i : Int) (l : start es.length<i) :
    load s es i=Station.code.right.read (i-(start es.length+1)).toNat := by
  have u := Register.abovePatch (fun w => sizeOf (jobs w.tail).length)
    (fun w => start (jobs w.tail).length+1) board (s::pack es) i
    (by simp only [List.tail_cons,unpack];omega)
    (by simp only [List.tail_cons,unpack];unfold start port center;omega)
  simp only [List.tail_cons,unpack] at u
  exact u

theorem single (es : List Job) :
    Mast.flip (load false es) (start es.length)=load true es := by
  funext i
  rcases Int.lt_trichotomy i (start es.length) with l|e|u
  · rw [Mast.flip,if_neg (by omega),(initial false _).2 _ l,(initial true _).2 _ l]
  · rw [e,Mast.flip,if_pos rfl,(initial false _).1,(initial true _).1];rfl
  rw [Mast.flip,if_neg (by omega),above _ _ _ u,above _ _ _ u]

theorem encoded (s : Bool) (es : List Job) :
    detector.eventually (load s es) ↔ result s es=true := (initial _ _).accept

theorem bounds (s : Bool) (es : List Job) :
    start es.length=854+115126*↑es.length ∧ date es.length=5529+744011*es.length ∧
    (code.data (s::pack es)).length=22925+3091170*es.length := by
  simp only [code,Restart.install,List.length_ofFn,List.tail_cons,unpack]
  unfold start port center sizeOf date stop extent contact elapsed width Buffer.spanTime base
  omega

end Rule30.HiddenTile.Pine
