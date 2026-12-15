import Rule30.CompassBellCrestTempoFieldTapResult

/-! A finite encoding for the addressed test. The pair supplied
to the encoder is (command index, elapsed number of strobes).
All phases use the same calibrated Queue installation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FieldTap
open Fast (Clock raw)
open Pulse (Word)
open Plan (Target)

def source (p : Target) (w : Word) := Focus.age (Focus.Any.seed p) (launch 0 w)
def boardAt (p : Target) (w : Word) (k n : Nat) :=
  board (source p w) n (3*k) (permit p (3*k))
def reader (p : Target) (w : Word) (k n : Nat) :=
  clock (source p w) n (3*k) (permit p (3*k)) _ (Focus.power (raw p.prog))
def count (p : Target) (k n : Nat) : Nat :=
  let q := Focus.Any.seed p
  (↑(raw p.prog).length+2-q.tap (3*k+1)+pos q n-site 0).toNat

def code (p : Target) (f : Word → Nat × Nat) : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data w :=
    let (k,n) := f w
    List.ofFn fun i : Fin (count p k n) => boardAt p w k n (site 0+↑i.val)

variable (p : Target) (w : Word) (k n : Nat)

theorem loadedAt : (reader p w k n).Loaded p.prog :=
  loaded n (3*k) _ (c:=source p w) (Focus.power (raw p.prog))
    (Focus.agedLoaded _ _ (Focus.literal p.prog))

theorem fixed : Base (boardAt p w k n) (site 0) 47 := base _ _ _ _

theorem upper (i : Int) (hi : site 0+↑(count p k n)≤i) :
    boardAt p w k n i=false := by
  let q := Focus.Any.seed p
  let t := launch 0 w
  have r : Focus.origin q (↑(raw p.prog).length+2) := Focus.room _
  have f : q.tap (3*k+1)≤q.d := by unfold Clock.tap;omega
  have m := r.1
  have l : ↑(raw p.prog).length+2-q.tap (3*k+1)+pos q n≤i := by
    change site 0+↑(↑(raw p.prog).length+2-q.tap (3*k+1)+pos q n-site 0).toNat≤i at hi
    omega
  have g : pos (source p w) n≤i := by change pos q n≤i;omega
  have u : boardAt p w k n i=(source p w).x (i+shift (source p w) n (3*k)) :=
    retained _ _ _ _ 0 i (by omega)
  rw [u,shift,source,Focus.location]
  apply Focus.blank q _ r (q.P*t)
  change ↑(raw p.prog).length+2≤i+(q.tap (3*k+1)-pos q n)
  omega

theorem installed (f : Word → Nat × Nat) (e : f w=(k,n)) :
    (code p f).row w=boardAt p w k n := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  rw [e]
  dsimp only
  split
  · rename_i h
    rw [fixed _ _ _ _ _ h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [upper p w k n i (by omega)]
  simp [Watched.code,Period.read]

theorem length (f : Word → Nat × Nat) (e : f w=(k,n)) :
    ((code p f).data w).length=count p k n := by
  simp only [code,e,List.length_ofFn]

theorem response (f : Word → Nat × Nat) (z : f w=(k,n)) {s : CTS.Config p.prog}
    (l : launch 0 w+n=launch (3*k) s.tape) (a : s.phase=Queue.phase p.prog (3*k)) :
    let q := reader p w k n
    let x := (code p f).row w
    let t := q.P*n
    q.x=x ∧ q.Loaded p.prog ∧ q.State s n ∧ q.parse (q.row n) (3*k) s.tape=true ∧
      q.tap (3*k+1)+↑t=input t ∧ (q.Mark p.prog.size p.mark.val (q.row n) ↔ p.marked s) ∧
      (Prefix.alarm.eventually x ↔ p.marked s) ∧ (p.marked s → first x (date t)) := by
  let c := source p w
  have u : c.E+n=launch (3*k) s.tape := l
  have eq : (reader p w k n).E+n=launch (3*k) s.tape := l
  obtain ⟨r,v,b⟩ := state (c:=c) (p:=p) (Focus.power (raw p.prog)) u a
  dsimp only
  rw [installed p w k n f z]
  refine ⟨rfl,loadedAt ..,r,((reader p w k n).parsed eq ..).mpr ⟨rfl,rfl⟩,?_,v,b,?_⟩
  · rw [reader,selected,pos,show (clock (source p w) n (3*k) (permit p (3*k)) _
        (Focus.power (raw p.prog))).P=(source p w).P by rfl,Int.sub_add_cancel]
  intro h
  apply firstReport u
  exact ⟨decide_eq_true (a.symm.trans h.1),h.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FieldTap
