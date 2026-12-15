import Rule30.TagRelayStockGate
import Rule30.TagRelayStockSharp

/-! A fixed pair of background words, independent even of the rule table.
Three full cycles suffice for all fitting trajectories. The edited
comparison only requires its diagnostic queue to fit through the horizon. -/
namespace Rule30.TagRelay.Stock
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Serial (finalDetector west east)
open HiddenTile.Holly.Home.Queue (input fits Fits)
open HiddenTile.Ivy.Fifo (Word table line tick takeOne)
open Permit (issue diagnostic edited)

def uniform (p : CTS.Program) : Script := fun k => .permit (Permit.compile p k)
def encode (p : CTS.Program) (n : Nat) := install (fun _ => uniform p) (fun _ => n) input

private theorem east_of_end (e : Encoding) (w : Word) (j : Int)
    (b : e.start w+↑(e.data w).length≤j) (a : e.right=east) : e.row w j=false := by
  rw [Encoding.row,if_neg (by omega),dif_neg (by omega),a]
  simp [Period.read,east]

theorem common (p : Script) (n : Nat) (q : Word → Value) :
    Permit.Common (install (fun _ => p) (fun _ => n) q) := by
  intro w u j g
  have h := loaded (fun _ => p) (fun _ => n) q
  by_cases b : j<0
  · exact False.elim (g (((h w).base _ b).trans ((h u).base _ b).symm))
  refine ⟨by omega,?_⟩
  apply Decidable.byContradiction
  intro z
  apply g
  have e : Serial.left (anchor n)<0 := by unfold Serial.left anchor period;omega
  have v (d : Word) : (install (fun _ => p) (fun _ => n) q).row d j=false := by
    apply east_of_end _ _ _ _ rfl
    rw [install,Serial.plate,List.length_ofFn]
    change Serial.left (anchor n)+↑(Serial.width n)≤j
    unfold Serial.width
    omega
  exact (v w).trans (v u).symm

variable {p : CTS.Program} {w : Word} {x : Row} {k n : Nat} {v : Bool}

def Loaded (x : Row) (p : CTS.Program) (w : Word) (n : Nat) :=
  Ready x (uniform p) n 0 (input w)

theorem encoded (p : CTS.Program) (n : Nat) (w : Word) :
    Loaded ((encode p n).row w) p w n := loaded (fun _ => uniform p) (fun _ => n) input w

theorem direct (g : Fits p w) (j : Nat) :
    value (uniform p) (input w) j=input (line p w j) := Permit.stateAt g j

theorem Loaded.raw (h : Loaded x p w n) (g : Fits p w) (l : k≤n) :
    run x (period*k) 4=(!(line p w k).head?.getD false) ∧
    run x (period*k) 6=(line p w k)[1]?.getD false ∧
    run x (period*k) 7=(line p w k)[2]?.getD false := by
  have e := Packet.cells (Ready.atTurn h l)
  rw [direct g] at e
  exact ⟨e.1.trans (g k).bits.1,e.2.1.trans (g k).bits.2.1,e.2.2.trans (g k).bits.2.2⟩

theorem Loaded.gate (h : Loaded x p w n) (g : Fits p w) (l : k<n) :
    Permit.pin x k=(line p w k).head?.getD false ∧
    line p w (k+1)=issue (table p k) (line p w k) (Permit.pin x k) := by
  have a : Permit.pin x k=Permit.head (value (uniform p) (input w) k) := by
    rw [Permit.pin,Permit.date,run_add]
    exact (Ready.permit h l (a:=Permit.compile p k) rfl).pin
  rw [direct g,Permit.asHead (g k)] at a
  refine ⟨a,?_⟩
  rw [a,Ivy.Fifo.tick]
  cases line p w k with
  | nil => rfl
  | cons b d => cases b <;> rfl

theorem Loaded.spatial (h : Loaded x p w n) (g : Fits p w) (t : Nat) :
    detector.fires (run x t) ↔ ∃j,j≤n ∧ t=anchor j ∧ line p w j=[] := by
  simp only [Ready.spatial h,marked,direct g,(g _).empty]

theorem Loaded.terminal (h : Loaded x p w n) (g : Fits p w) (l : 3*p.size≤n) (t : Nat) :
    finalDetector.fires (run x t) ↔ t=anchor n ∧ Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [Ready.finalSpatial h,direct g,(g _).empty,answer g l]

def modified (p : CTS.Program) (w : Word) (k : Nat) (v : Bool) :=
  splice (uniform p) (input w) k
    (Permit.write (Permit.compile p k) (value (uniform p) (input w) k) v)

theorem Loaded.changed (h : Loaded x p w n) (l : k<n) (v : Bool) :
    Change x (uniform p) n (input w) k 62231 (Permit.change x k v) (modified p w k v) :=
  Ready.changedPermit h l (a:=Permit.compile p k) rfl v

def Valid (p : CTS.Program) (w : Word) (k : Nat) (v : Bool) (n : Nat) :=
  ∀m,m≤n → fits (diagnostic p w k v m)

theorem modified.at (g : Fits p w) (b : Valid p w k v n) (j : Nat) (l : j≤n) :
    modified p w k v j=input (diagnostic p w k v j) := by
  induction j with
  | zero => rw [modified,splice.old _ _ _ _ _ (by omega)];rfl
  | succ j ih =>
    rcases Nat.lt_trichotomy j k with a|rfl|a
    · rw [modified,splice.old _ _ _ _ _ (by omega),direct g,diagnostic.before _ _ _ _ (by omega)]
    · rw [modified,splice.now,direct g,diagnostic.at]
      exact Permit.issued (g j) (by rw [←diagnostic.at];exact b _ l)
    have e := b _ l
    rw [diagnostic,if_neg (by omega)] at e
    have d := ih (by omega)
    rw [modified] at d
    rw [modified,splice.future _ _ _ _ _ (by omega),d,diagnostic,if_neg (by omega)]
    exact Permit.taken (b _ (by omega)) e

theorem Loaded.spatialEdit (h : Loaded x p w n) (g : Fits p w) (l : k<n)
    (b : Valid p w k v n) (t : Nat) :
    detector.fires (edited x k v t) ↔ ∃j,j≤n ∧ t=anchor j ∧ diagnostic p w k v j=[] := by
  have a : detector.fires (edited x k v t) ↔ marked n (modified p w k v) t :=
    (h.changed l v).spatial t
  rw [a]
  apply exists_congr
  intro j
  apply and_congr_right
  intro u
  rw [modified.at g b _ u,(b j u).empty]

theorem Loaded.terminalEdit (h : Loaded x p w n) (g : Fits p w) (l : k<n)
    (b : Valid p w k v n) (t : Nat) :
    finalDetector.fires (edited x k v t) ↔ t=anchor n ∧ diagnostic p w k v n=[] := by
  have a : finalDetector.fires (edited x k v t) ↔ t=anchor n ∧ modified p w k v n=4 :=
    (h.changed l v).finalSpatial t
  rw [a,modified.at g b _ (Nat.le_refl _),(b _ (Nat.le_refl _)).empty]

theorem fixed (p : CTS.Program) (r : Nat) :
    let n := 3*p.size+r
    ∃e : Encoding,e.left=west ∧ e.right=east ∧ Permit.Common e ∧ ∀w,
      let x := e.row w
      (e.data w).length≤10817+709278*n ∧ Loaded x p w n ∧ (Fits p w →
        (∀t,finalDetector.fires (run x t) ↔ t=anchor n ∧ Halts CTS.next CTS.halted (CTS.initial p w)) ∧
        (∀t,detector.fires (run x t) ↔ ∃j,j≤n ∧ t=anchor j ∧ line p w j=[]) ∧
        ∀k,k<n → Permit.pin x k=(line p w k).head?.getD false ∧
          line p w (k+1)=issue (table p k) (line p w k) (Permit.pin x k) ∧
          (∀i,edited x k (!Permit.pin x k) (Permit.date k) i≠run x (Permit.date k) i ↔ i=3379) ∧
          ∀v,Valid p w k v n → ∀t,
            (detector.fires (edited x k v t) ↔ ∃j,j≤n ∧ t=anchor j ∧ diagnostic p w k v j=[]) ∧
            (finalDetector.fires (edited x k v t) ↔ t=anchor n ∧ diagnostic p w k v n=[])) := by
  intro n
  refine ⟨encode p n,rfl,rfl,common _ _ _,fun w =>
    ⟨size (fun _ => uniform p) (fun _ => n) input w,encoded _ _ _,fun g => ?_⟩⟩
  have h := encoded p n w
  exact ⟨h.terminal g (by unfold n;omega),h.spatial g,fun k l =>
    ⟨(h.gate g l).1,(h.gate g l).2,Permit.one _ _,
      fun _ b t => ⟨h.spatialEdit g l b t,h.terminalEdit g l b t⟩⟩⟩

end Rule30.TagRelay.Stock
