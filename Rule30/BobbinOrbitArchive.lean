import Rule30.BobbinOrbitCode

/-!
A readout of the complete live FIFO at sweep boundaries. The last
eastern one fixes the number of available slots. Each old slot is
read by a finite triangular map on the current eastern suffix. No
previous row or observer state is needed. This is a passive reader,
separate from the unassisted controller and alarm.
-/
namespace Rule30.ForwardLoom.Bobbin.Orbit
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Holly.Home (period)
open Quad.Command.BobbinStation.Flight (Blank launch)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 650000

def time (k : Nat) := stamp k+301
def endSite (k : Nat) : Int := 64021+↑(time k)
def index (b : Int) := (b-64322).toNat/69537
def lag (k i : Nat) := time k-(stamp i+305)
def location (k i : Nat) : Int := 2426+↑(lag k i)
def slice (z : Row) (k i : Nat) := launch z (endSite k) (lag k i)
def ticket (z : Row) (k i : Nat) := printout (slice z k i)

def records (z : Row) (k : Nat) : Nat → Word
  | 0 => []
  | i+1 => records z k i++(if ticket z k i=Y then ticket z k i else [])

def tape (z : Row) (b : Int) :=
  records z (index b) (index b)++glyph z

variable {k i : Nat} {x y : Row}

theorem measured (k : Nat) : Last (register k) (endSite k) :=
  edge.after (time k)

theorem indexEnd (k : Nat) : index (endSite k)=k := by
  unfold index endSite time stamp period
  omega

theorem whereSlot (l : i<k) :
    lag k i=69537*(k-i)-4 ∧ 64022<location k i ∧ location k i+4<endSite k := by
  unfold location endSite lag time stamp period
  omega

theorem archived (l : i<k) :
    ticket (register k) k i=issue (row false) i := by
  have e : time k=stamp i+305+lag k i := by
    unfold lag time stamp period
    omega
  have g := inverse (edge.2.later (stamp i+305)) (lag k i)
  rw [←run_add,←e,Int.add_assoc,←Int.natCast_add,←e] at g
  unfold ticket slice endSite register issue
  rw [show stamp k+301=time k by rfl,g]

theorem archiveLocal (l : i<k) (g : Blank x (endSite k))
    (e : ∀ j : Int, location k i≤j → x j=register k j) :
    ticket x k i=issue (row false) i := by
  have u := localCode (j:=2426) (d:=lag k i) g (measured k).2 e
  rw [←archived l,ticket,ticket,slice,slice,printout,printout]
  rw [u _ (by decide),u _ (by decide),u _ (by decide),u _ (by decide),u _ (by decide)]

theorem population (g : ∀ i<k,ticket x k i=issue (row false) i)
    (l : i≤k) : records x k i=copies Y (i/3) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [records,ih (by omega),g i (by omega)]
    by_cases e : i%3=2
    · rw [if_pos ((returning i).2.mpr e),(returning i).2.mpr e,
        show (i+1)/3=i/3+1 by omega,copies.back]
    rw [if_neg (fun h => e ((returning i).2.mp h)),List.append_nil,
      show (i+1)/3=i/3 by omega]

theorem entire (k : Nat) {b : Int} (last : Last (register k) b) :
    At (seed 0 false) (mark 0 k) 4 (tape (register k) b) := by
  have g := population (x:=register k) (k:=k) (fun _ u => archived u) (Nat.le_refl k)
  have a : glyph (register k)=letter k := (returning k).1
  rw [last.unique (measured k),tape,indexEnd,g,a]
  simpa [size] using live 0 k

theorem cut (k : Nat) (b : Bool) :
    let x := run (branchRow k b) 301
    Last x (endSite (3*k)) ∧ tape x (endSite (3*k))=bank k (switch b) := by
  let z := run (branchRow k b) 301
  have q (j : Int) (l : 2872<j) : z j=register (3*k) j := by
    change run _ _ _=_
    rw [register,run_add]
    apply light_cone
    intro a lo _
    rw [branchRow,HiddenTile.Holly.Home.Hub.replace,if_neg (by omega)]
    rfl
  have e : 2872<endSite (3*k) := by unfold endSite;omega
  have h : Last z (endSite (3*k)) :=
    ⟨(q _ e).trans (measured _).1,fun _ u =>
      (q _ (by omega)).trans ((measured _).2 _ u)⟩
  refine ⟨h,?_⟩
  have g : ∀ i<3*k,ticket z (3*k) i=issue (row false) i :=
    fun _ l => archiveLocal l h.2 (fun j u => q j (by have := (whereSlot l).2.1;omega))
  change tape z _=_
  have t : glyph z=switch b := (response k b).1
  rw [tape,indexEnd,population g (Nat.le_refl _),t,show 3*k/3=k by omega]
  rfl

end Rule30.ForwardLoom.Bobbin.Orbit
