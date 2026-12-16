import Rule30.TagRelayHeadBook
import Rule30.TagRelayHeadOld

/-! Every original and generated source digit reaches the very same
uncomplemented site on every turn. Old material occurs once in the
controller. The generated part uses a fixed schedule of commands. -/
namespace Rule30.TagRelay.Head
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Ivy.Fifo (Word)

def digit (ds : Word) (k : Nat) := ds[k-3]?.getD false
def script (ds : Word) : Stock.Script := fun k =>
  if k<3 then .toggle Hub.first else if k<startOf ds then Old.card (digit ds k)
  else (active (mode (k-startOf ds))).card
def mem (ds : Word) (i : Value) := Stock.value (script ds) i
def read (ds : Word) (k : Nat) (i : Value) :=
  if 3≤k ∧ k<startOf ds then digit ds k else Hub.first i

variable {x y : Row} {i : Value} {a b c : Bool} {ds : Word} {n k : Nat}

theorem boot (ds : Word) (l : k<3) : script ds k=.toggle Hub.first :=
  if_pos l

theorem crossing (ds : Word) (l : 3≤k) (u : k<startOf ds) :
    script ds k=Old.card (digit ds k) := by rw [script,if_neg (by omega),if_pos u]

theorem suffix (ds : Word) (j : Nat) :
    script ds (startOf ds+j)=(active (mode j)).card := by
  rw [script,if_neg (by unfold startOf;omega),if_neg (by omega),Nat.add_sub_cancel_left]

theorem present (h : Stock.Round x i (script ds k) y) : run x 66987 1184=read ds k i := by
  by_cases b : k<3
  · rw [boot ds b] at h
    rw [read,if_neg (by omega)]
    exact Toggle.Round.pin (y:=y) (o:=Hub.first) h
  by_cases u : k<startOf ds
  · rw [crossing ds (by omega) u] at h
    rw [read,if_pos (by omega)]
    exact Round.observed (p:=Old.path (digit ds k)) (i:=i) (y:=y) h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt u)
  rw [suffix] at h
  rw [read,if_neg (by omega)]
  exact Round.observed (p:=(active (mode j)).path) (i:=i) (y:=y) h

theorem mem.step (ds : Word) (i : Value) (j : Nat) :
    mem ds i (j+1)=(script ds j).step (mem ds i j) := Stock.value.step _ _ _

theorem mem.one (ds : Word) (a b c : Bool) :
    mem ds (triple a b c) 1=triple b c a := by
  rw [mem.step,boot ds (by decide)]
  exact (by decide +kernel : ∀a b c,Toggle.next Hub.first (triple a b c)=triple b c a) _ _ _

theorem mem.two (ds : Word) (a b c : Bool) :
    mem ds (triple a b c) 2=triple c a b := by
  rw [mem.step,one,boot ds (by decide)]
  exact (by decide +kernel : ∀a b c,Toggle.next Hub.first (triple a b c)=triple b c a) _ _ _

theorem mem.three (ds : Word) (i : Value) : mem ds i 3=i := by
  rw [←pack i,mem.step,two,boot ds (by decide)]
  exact (by decide +kernel : ∀a b c,Toggle.next Hub.first (triple a b c)=triple b c a) _ _ _

theorem mem.held (ds : Word) (i : Value) (b : 3≤k) (u : k≤startOf ds) : mem ds i k=i := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le b
  induction m with
  | zero => exact three ds i
  | succ m ih =>
    rw [←Nat.add_assoc,step,crossing ds (by omega) (by omega),Old.keeps]
    exact ih (by omega) (by omega)

theorem mem.released (ds : Word) (i : Value) (j : Nat) :
    mem ds i (startOf ds+j)=flow i j := by
  induction j with
  | zero => exact held ds i (by unfold startOf;omega) (by omega)
  | succ j ih =>
    rw [←Nat.add_assoc,step,suffix,ih,flow]
    rfl

theorem actual (a b c : Bool) (h : older ds) (k : Nat) :
    read ds k (mem ds (triple a b c) k)=showHead (source a b c ds k) := by
  by_cases l : k<3
  · rw [read,if_neg (by omega)]
    obtain ⟨q,r,s⟩ := source.early a b c ds
    have e : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases e with rfl|rfl|rfl
    · rw [q];exact (digits a b c).1
    · rw [mem.one,r,(digits _ _ _).1]
    rw [mem.two,s,(digits _ _ _).1]
  by_cases u : k<startOf ds
  · rw [read,if_pos (by omega)]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
    rw [source.read _ _ _ h (by unfold startOf at u;omega),digit,Nat.add_sub_cancel_left]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt u)
  rw [read,if_neg (by omega),mem.released]
  exact (accurate a b c h j).1

def Ready (x : Row) (a b c : Bool) (ds : Word) (n : Nat) :=
  Stock.Ready x (script ds) n 0 (triple a b c)

theorem Ready.pin (g : Ready x a b c ds n) (h : older ds) (l : k<n) :
    Stock.pin x k=showHead (source a b c ds k) := by
  rw [Stock.pin,run_add,←actual _ _ _ h]
  exact present ((Stock.Ready.atTurn g (Nat.le_of_lt l)).round l)

theorem Ready.issued (g : Ready x a b c ds n) (h : older ds) (l : k<n) :
    source a b c ds (k+1)=Permit.issue (Ivy.Fifo.table program k) (source a b c ds k) (Stock.pin x k) := by
  rw [source.step,g.pin h l]
  cases source a b c ds k with
  | nil => rfl
  | cons q w => cases q <;> rfl

theorem Ready.retained (g : Ready x a b c ds n) (l : 3≤k) (u : k≤startOf ds) (d : k≤n) :
    run x (period*k) 4=(!a) ∧ run x (period*k) 6=b ∧ run x (period*k) 7=c := by
  have w := Packet.cells (Stock.Ready.atTurn g d)
  rw [show Stock.value (script ds) (triple a b c) k=triple a b c from mem.held _ _ l u] at w
  have z := digits a b c
  exact ⟨w.1.trans (by simpa [Hub.first] using congrArg Bool.not z.1),w.2.1.trans z.2.1,w.2.2.trans z.2.2⟩

theorem Ready.generated (g : Ready x a b c ds n) (h : older ds) (l : startOf ds+k≤n) :
    let t := period*(startOf ds+k)
    let i := codeValue [run x t 4,run x t 6,run x t 7]
    book k i=source a b c ds (startOf ds+k) ∧
      run x t 4=(!showHead (source a b c ds (startOf ds+k))) := by
  have w := Packet.cells (Stock.Ready.atTurn g l)
  rw [show Stock.value (script ds) (triple a b c) (startOf ds+k)=flow (triple a b c) k
    from mem.released _ _ _] at w
  change run x _ 4=_ ∧ run x _ 6=_ ∧ run x _ 7=_ at w
  dsimp only
  rw [w.1,w.2.1,w.2.2]
  have e (v : Value) : codeValue [v.val.testBit 2,v.val.testBit 1,v.val.testBit 0]=v :=
    by decide +revert +kernel
  rw [e,queue _ _ _ h,←(accurate _ _ _ h k).1,Hub.first,Bool.not_not]
  exact ⟨rfl,rfl⟩

end Rule30.TagRelay.Head
