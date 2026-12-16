import Rule30.PentaTempoWrap

/-! The first two directory bits select the carry and the wrap
class. Every subtree within one class has equal-width leaves,
including the padding for unused addresses. -/
namespace Rule30.Penta.Tempo
set_option Elab.async false

variable {α : Type}

def Double (c : Controller α) := ∀ q a,(c.output q a).length=2
def pageSize (S : List α) (b : Bool) := treeWidth (room S b) (depth S)
def combined (S : List α) := pageSize S false+pageSize S true
def volume (S : List α) := 382*(191*combined S)

def rent (S : List α) (b : Bool) :=
  5*volume S+(3380*(191*combined S)+
    (1690*combined S+treeCost (room S b) (depth S)))

variable [DecidableEq α] (S : List α) (c : Controller α) (m : α → Bool)

def leaf (q b : Bool) (y : List Bool) :=
  match S[value y]? with
  | none => List.replicate (room S b) (3 : Digit)
  | some a => code S c m b (c.output q a)

def page (q b : Bool) := tree (depth S) (leaf S c m q b)
def book (q : Bool) := fork (page S c m q false) (page S c m q true)
def directory := fork (book S c m false) (book S c m true)

theorem leafSize (d : Double c) (q b : Bool) (y : List Bool) :
    (leaf S c m q b y).length=room S b := by
  rw [leaf]
  split
  · exact List.length_replicate
  exact codeWidth _ _ _ _ _ (d _ _)

theorem pageLen (d : Double c) (q b : Bool) : (page S c m q b).length=pageSize S b :=
  treeLen _ _ _ (leafSize S c m d q b)

theorem bookLen (d : Double c) (q : Bool) : (book S c m q).length=191*combined S := by
  rw [book,forkWidth,pageLen S c m d,pageLen S c m d,combined,Nat.mul_add]

theorem directoryLen (d : Double c) : (directory S c m).length=volume S := by
  rw [directory,forkWidth,bookLen S c m d,bookLen S c m d,volume]
  omega

theorem pageRun (P : Tape) (d : Double c) (q b : Bool) (a : α) (ha : a∈S) :
    Flow P (path (address S a)) (path (address S a)) (page S c m q b)
      (code S c m b (c.output q a)) (treeCost (room S b) (depth S)) := by
  have t : S.idxOf a<2^depth S := Nat.lt_trans (List.idxOf_lt_length ha) Nat.lt_log2_self
  have x := treeRun P _ (address S a) _ (leafSize S c m d q b)
  have k : leaf S c m q b (address S a)=code S c m b (c.output q a) := by
    rw [leaf,address,bits.exact _ _ t,index ha]
  rw [show (address S a).length=depth S from bits.size _ _,k] at x
  exact x

theorem bookRun (P : Tape) (d : Double c) (q b : Bool) (a : α) (ha : a∈S) :
    Flow P (query S b a) (query S b a) (book S c m q)
      (code S c m b (c.output q a)) (1690*combined S+treeCost (room S b) (depth S)) := by
  have x := forkRun P b (page S c m q false) (page S c m q true)
  rw [pageLen S c m d,pageLen S c m d,←Nat.mul_add,
    show (if b then page S c m q true else page S c m q false)=page S c m q b by
      cases b <;> rfl] at x
  exact x.follow (pageRun S c m P d q b a ha)

theorem issue (d : Double c) (q b : Bool) (a : α) (ha : a∈S) :
    let P := directory S c m
    let i := channel q (query S b a)
    Flow P i i [4] (code S c m b (c.output q a)) (rent S b) := by
  let P := directory S c m
  have x := forkRun P q (book S c m false) (book S c m true)
  rw [bookLen S c m d,bookLen S c m d,
    show (if q then book S c m true else book S c m false)=book S c m q by cases q <;> rfl] at x
  have e : send P 0 [4]=⟨0,P⟩ := by
    rw [send,zeroProgram]
    change (⟨0,P++[]⟩ : State)=_
    rw [List.append_nil]
  have f := Flow.head e (x.follow (bookRun S c m P d q b a ha))
  have r : cost P [4]=5*volume S := by
    rw [cost,cost,Nat.add_zero,show price P 4=5*P.length by rfl]
    exact congrArg (5*·) (directoryLen S c m d)
  rw [r,show 1690*(191*combined S)+1690*(191*combined S)=3380*(191*combined S) by omega] at f
  exact f

end Rule30.Penta.Tempo
