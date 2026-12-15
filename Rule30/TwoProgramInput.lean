import Rule30.TwoProgramStep

/-!
A single binary encoding for all finite phase tables. A table with
m+1 phases contains m+1 records (next, less, equal, greater).
The decoder normalizes out-of-range labels modulo the table size.
-/
namespace Rule30.Two.Program
open Double.Live
open Double.Live.Route (alarm)
open Rotor.Front.Pair.Compass.Four.Signed (bits value)

structure Line where
  go : Nat
  lt : Bool
  eq : Bool
  gt : Bool
  deriving Inhabited, Repr, DecidableEq

def Line.accept (r : Line) : Ordering → Bool
  | .lt => r.lt
  | .eq => r.eq
  | .gt => r.gt

variable {m : Nat}

private def put : Nat → List Bool → List Bool
  | 0, rest => false::rest
  | n+1, rest => true::put n rest

private def get : List Bool → Nat × List Bool
  | true::rest => let a := get rest; (a.1+1,a.2)
  | false::rest => (0,rest)
  | [] => (0,[])

private theorem get_put (n : Nat) (rest : List Bool) : get (put n rest)=(n,rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [put,get,ih]

private def putLines : List Line → List Bool → List Bool
  | [], u => u
  | a::r, u => put a.go (a.lt::a.eq::a.gt::putLines r u)

private def getLines : Nat → List Bool → List Line × List Bool
  | 0, u => ([],u)
  | n+1, u =>
    let a := get u
    match a.2 with
    | l::e::g::rest =>
      let v := getLines n rest
      (⟨a.1,l,e,g⟩::v.1,v.2)
    | _ => ([],[])

private theorem get_put_lines (rs : List Line) (u : List Bool) :
    getLines rs.length (putLines rs u)=(rs,u) := by
  induction rs with
  | nil => rfl
  | cons a r ih => simp only [List.length_cons,putLines,getLines,get_put,ih]

def lines (p : Table (Fin (m+1))) : List Line :=
  List.ofFn fun a => ⟨(p.next a).val,p.accept a .lt,p.accept a .eq,p.accept a .gt⟩

def label (m n : Nat) : Fin (m+1) := ⟨n%(m+1),Nat.mod_lt _ (by omega)⟩

def table (m : Nat) (rs : List Line) : Table (Fin (m+1)) :=
  let r := fun a : Fin (m+1) => rs[a.val]?.getD default
  ⟨fun a => label m (r a).go,fun a => (r a).accept⟩

theorem table_lines (p : Table (Fin (m+1))) : table m (lines p)=p := by
  have e (a : Fin (m+1)) : (lines p)[a.val]?.getD default=
      ⟨(p.next a).val,p.accept a .lt,p.accept a .eq,p.accept a .gt⟩ := by
    rw [lines,List.getElem?_eq_getElem (by rw [List.length_ofFn];exact a.isLt),
      List.getElem_ofFn]
    rfl
  have n : (table m (lines p)).next=p.next := by
    funext a
    simp only [table,e,label,Nat.mod_eq_of_lt (p.next a).isLt]
  have f : (table m (lines p)).accept=p.accept := by
    funext a o
    simp only [table,e]
    cases o <;> rfl
  cases p
  rw [Table.mk.injEq] at *
  exact ⟨n,f⟩

def input (p : Table (Fin (m+1))) (q : Fin (m+1)) (i j w : Nat) :=
  put m (put q.val (putLines (lines p) (put i (put j (bits w)))))

def parse (v : List Bool) : Job :=
  let d := get v
  let a := get d.2
  let r := getLines (d.1+1) a.2
  let b := get r.2
  let c := get b.2
  Route.job (mask (table d.1 r.1) (label d.1 a.1)) b.1 c.1 (value c.2).toNat

def encoder := encoding parse

variable (p : Table (Fin (m+1))) (q : Fin (m+1)) (i j w : Nat)

theorem parse_input : parse (input p q i j w)=Route.job (mask p q) i j w := by
  have len : (lines p).length=m+1 := List.length_ofFn
  have inv (u : List Bool) : getLines (m+1) (putLines (lines p) u)=(lines p,u) :=
    len ▸ get_put_lines (lines p) u
  have a : label m q.val=q := by simp [label,Nat.mod_eq_of_lt q.isLt]
  unfold parse input
  rw [get_put]
  simp [get_put,inv,table_lines,a,value.bits]

theorem prepare : encoder.row (input p q i j w)=
    seed (Route.trainX (mask p q) i) (Route.trainY j) w := by
  rw [encoder,encoded,parse_input];rfl

theorem ready : Ready p q i j (encoder.row (input p q i j w)) := by
  rw [prepare]
  exact fits_seed _ _ _

theorem valid : (simulation p).Rel ⟨.x q,i,j⟩ (encoder.row (input p q i j w)) :=
  Rel.x (ready p q i j w)

theorem correct :
    Halts (step (program p)) (stopped (program p)) ⟨.x q,i,j⟩ ↔
    alarm.eventually (encoder.row (input p q i j w)) :=
  (simulation p).correct (valid p q i j w)

theorem classification :
    Halts (step (program p)) (stopped (program p)) ⟨.x q,i,j⟩ ↔
    p.accept (iterateSource p.next q (min i j)) (compare i j)=true := by
  rw [correct p q i j 0,Detector.eventually]
  simp only [(ready p q i j 0).fires,mask,exists_eq_left]

end Rule30.Two.Program
