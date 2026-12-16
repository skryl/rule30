import Rule30.CopperEqualClock

/-! At contact the actual tap at site 30 is the input bit XOR a fixed
reference polarity. One ordinary step normalizes it at site 31.
Changing only site 30 at contact vetoes the packet. -/
namespace Rule30.Copper.Equal
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)

variable (q : Setup) (b : Bool)

def readRow := run (start q b) (date q)
def switched (x : Row) : Row := fun i => if i=30 then !(x i) else x i

theorem atRank (i : Int) (l : -268≤i) :
    run (start q false) (Loop.span q) i=Loop.plate q.k false i := by
  have r (x : Row) (e : ∀ j>pin q,x j=run (Loop.start q true) 1 j) :
      run x (Loop.span q) i=x (i-↑(Loop.span q)) := by
    have a := returns q e (i-↑(Loop.span q)) (by rw [position];omega)
    rw [frame,Int.sub_add_cancel] at a
    exact a
  have z := r _ (upper q)
  rw [restored] at z
  rw [r _ (ahead q false),start,position,←z,target,Loop.edited]
  by_cases v : i=31
  · subst i;rw [if_pos rfl,Loop.polarity]
  rw [if_neg (by omega),if_neg v]

theorem leading (i : Int) (l : 30<i) : readRow q b i=Loop.tail q.k i := by
  have h : readRow q b i=run (run (Loop.start q true) 1) (date q) i :=
    light_cone (fun m u _ => ahead q b m (by have := contact q;omega))
  rw [h,←run_add,Nat.add_comm 1,full]
  exact Loop.leading q true _ (by omega)

theorem signal : readRow q b 30=(b ^^ Loop.direct q.k) := by
  have u : step (readRow q b) 31=b := by
    rw [readRow,←run,Nat.succ_eq_add_one,full]
    cases b
    · rw [atRank q 31 (by decide),Loop.polarity]
    rw [idle,restored,high]
  change localRule (readRow q b 30) (readRow q b 31) (readRow q b 32)=b at u
  rw [leading q b 31 (by decide),Loop.selected] at u
  cases a : Loop.direct q.k with
  | false =>
    rw [a,leading q b 32 (by decide),Loop.stripped q.k a _ (by decide) (by decide)] at u
    simpa [localRule] using u
  | true =>
    rw [a] at u
    simp [localRule] at u
    simpa using u

theorem location (e t : Nat) (h : 3*t=date q) :
    let c := clock q b e
    c.tap (rank q.k)+↑(date q)=30 ∧ c.x (c.tap (rank q.k))=b ∧
    c.row t (c.tap (rank q.k))=(b ^^ Loop.direct q.k) := by
  dsimp only
  rw [tap,Clock.row,show (clock q b e).P=3 from rfl,h,frame,contact]
  exact ⟨rfl,initial _ _,signal q b⟩

private theorem keys (k : Nat) :
    Loop.plate k false 29=Loop.direct k ∧ Loop.plate k false 30=false ∧
    Loop.plate k true 29=true ∧ Loop.plate k true 30=(!(Loop.direct k)) := by
  unfold Loop.plate Loop.word
  simp only [if_pos (by decide : (29:Int)≤31),if_pos (by decide : (30:Int)≤31)]
  cases e : Loop.direct k <;> decide +kernel

private theorem switchRule : ∀a b c p d : Bool,
    c=p → localRule a b c=p → localRule b c p=false → localRule c p d=false →
    localRule a b (!c)=true ∧ localRule b (!c) p=(!p) ∧ localRule (!c) p d=true := by
  intro a b c p d
  cases a <;> cases b <;> cases c <;> cases p <;> cases d <;> decide +kernel

private theorem transferredPlate (k : Nat) (x : Row)
    (a : ∀j : Int, -268≤j → step x j=Loop.plate k false j)
    (p : x 31=Loop.direct k) (j : x 30=x 31) (i : Int) (l : -268≤i) :
    step (switched x) i=Loop.plate k true i := by
  by_cases f : i<29 ∨ 31<i
  · rw [←Loop.otherSites k i f,←a _ l,step,switched,switched,switched,
      if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rfl
  obtain ⟨u,v,g,r⟩ := keys k
  have z := (a 29 (by decide)).trans u
  have h := (a 30 (by decide)).trans v
  have y := (a 31 (by decide)).trans (Loop.polarity k false)
  rw [step] at z h y
  change localRule (x 29) (x 30) (x 31)=false at h
  have s := switchRule (x 28) (x 29) (x 30)
    (x 31) (x 32) j (z.trans p.symm) h y
  have atSites : step (switched x) 29=true ∧
      step (switched x) 30=(!(x 31)) ∧
      step (switched x) 31=true := by
    exact s
  rcases (show i=29 ∨ i=30 ∨ i=31 by omega) with rfl|rfl|rfl
  · exact atSites.1.trans g.symm
  · exact atSites.2.1.trans ((congrArg Bool.not p).trans r.symm)
  exact atSites.2.2.trans (Loop.polarity _ _).symm

theorem vetoPlate (i : Int) (l : -268≤i) :
    step (switched (readRow q false)) i=Loop.plate q.k true i := by
  have a (j : Int) (u : -268≤j) : step (readRow q false) j=Loop.plate q.k false j := by
    rw [readRow,←run,Nat.succ_eq_add_one,full,atRank q _ u]
  have p := (leading q false 31 (by decide)).trans (Loop.selected q.k)
  exact transferredPlate _ _ a p (by rw [p,signal,Bool.false_xor]) _ l

end Rule30.Copper.Equal
