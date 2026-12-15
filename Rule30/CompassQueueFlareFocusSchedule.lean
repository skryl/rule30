import Rule30.CompassQueueFlareFocusPath

/-! A finite encoding at a supplied address and strobe. The
specification requires a proof of the timing rule and of continued
source activity up to that step. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path
open Pulse (Word)
open Fast (Clock raw shape)
open CTS (Program initial next)
open Plan (Target)

variable (p : Program) (w : Word) (k n : Nat)

def seed := rawOrigin (raw p)
def duration := (seed p).P*n
def cell := Key.tap (station (duration p n))
def start := facing (seed p) (launch 0 w) n (3*k)
def reader := Focus.clock (age (seed p) (launch 0 w)) n (3*k) _ (power (raw p))

def size := (↑(raw p).length+2-(seed p).tap (3*k+1)+pos (seed p) n-site 0).toNat

def code (steps ticks : Word → Nat) : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data u := List.ofFn fun i : Fin (size p (steps u) (ticks u)) =>
    start p u (steps u) (ticks u) (site 0+↑i.val)

theorem loaded : (reader p w k n).Loaded p :=
  Focus.loaded (c:=age (seed p) (launch 0 w)) (power (raw p)) _ _
    (agedLoaded _ _ (literal _))

theorem wall : Base (start p w k n) (site 0) 47 := base _ _ _

theorem last (i : Int) (l : site 0+↑(size p k n)≤i) :
    start p w k n i=false := by
  let q := seed p
  let e := launch 0 w
  let r : Int := ↑(raw p).length+2
  have b : origin q r := room _
  have z := b.1
  have a : q.tap (3*k+1)≤q.d := by unfold Clock.tap;omega
  change site 0+↑(r-q.tap (3*k+1)+pos q n-site 0).toNat≤i at l
  have h : pos (age q e) n≤i := by change pos q n≤i;omega
  change board (age q e) n (3*k) i=false
  rw [before _ _ _ _ h,shift,location]
  apply blank q r b
  change r≤i+(q.tap (3*k+1)-pos q n)
  omega

theorem encoded (f g : Word → Nat) :
    (code p f g).row w=start p w (f w) (g w) := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    rw [wall p w _ _ i h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [last p w _ _ i (by omega)]
  simp [Watched.code,Period.read]

theorem aligned :
    Key.Aligned (reader p w k n) n (3*k) :=
  Focus.aligned (c:=age (seed p) (launch 0 w)) (power _) _ _

theorem position : (reader p w k n).tap (3*k+1)+↑(duration p n)=cell p n := by
  unfold reader
  rw [Focus.selected]
  change cell p n-↑(duration p n)+↑(duration p n)=_
  omega

theorem guard (t : Nat) (l : t<duration p n) :
    ¬lit (run (start p w k n) t) ∧ ¬Key.event (run (start p w k n) t) := by
  have g := Key.clear (Key.starting (wall p w k n))
    (opening (age (seed p) (launch 0 w)) n (3*k)) (Nat.le_of_lt l)
  exact ⟨g.1,fun z => Nat.ne_of_lt l (g.2.mp z)⟩

variable {p : Program} {w : Word} {k n : Nat}

theorem result (a : live p w k) (b : elapsed p w k=n) :
    let c := reader p w k n
    let x := start p w k n
    let s := state p w k
    c.State s n ∧ c.parse (c.row n) (3*k) s.tape=true ∧
      (rings x ↔ s.tape.head?=some true) ∧
      (s.tape.head?=some true → first x (315+209*duration p n)) ∧
      (rings (Copy.flip (run x (duration p n)) (cell p n)) ↔ ¬rings x) := by
  obtain ⟨v,f⟩ := reaches a
  rw [b] at f
  have e : (age (seed p) (launch 0 w)).E+n=launch (3*k) (state p w k).tape := f
  have g : (reader p w k n).E+n=launch (3*k) (state p w k).tape := f
  exact ⟨⟨_,v,g⟩,((reader p w k n).parsed g ..).mpr ⟨rfl,rfl⟩,
    detects e,firstAlarm e,Key.diagnostic (Key.starting (wall p w k n))
      (opening (age (seed p) (launch 0 w)) n (3*k))⟩

theorem preceding (a : live p w k) (b : elapsed p w k=n) (i : Nat) (l : i<k) :
    let c := reader p w k n
    let u := elapsed p w i
    let s := state p w i
    u<n ∧ c.State s u ∧ c.parse (c.row u) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ d,c.RawMove (shape p) (c.row u) d ↔ d=t) ∧
        u+t=elapsed p w (i+1) ∧ c.State (next s) (u+t) := by
  subst n
  exact ⟨earlier (loaded p w k (elapsed p w k)) rfl a l,move (loaded p w k (elapsed p w k)) rfl
    (fun j u => a j (by omega))⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path
