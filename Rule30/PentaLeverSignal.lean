import Rule30.PentaLeverSlots

/-! The stationary alarm is automatic. Changing just the generated
output head reverses both the logical continuation and the physical
verdict on every pair with fewer ones in the first field. -/
namespace Rule30.Penta.Slant.Lever
open HiddenTile
open HiddenTile.Ivy.Fifo (Word config)
open HiddenTile.Balance (detector firstAt launch arrival)
set_option Elab.async false

def encoded (a : Bool) (u v : Word) := machine a (lhs u) (rhs u v)
def data (u v : Word) := payload (lhs u) (rhs u v)
def threshold (u v : Word) := (rhs u v).length-1
def atWrite (u v : Word) := pin (threshold u v) (data u v)
def tail (l r : Word) := false::false::(words false l ++ words true r)

theorem widths (u v : Word) :
    (lhs u).length=2+6*u.length ∧ (rhs u v).length=3*(u.length+v.length+1) := by
  simp [lhs,rhs,pad,triple];omega

theorem score (l r : Word) :
    (payload l r).count true<r.length-1 ↔ l.count true+1<r.count true := by
  have h := Curtain.counts r
  rw [payload,List.count_append,List.count_append,h.2]
  simp [lead,List.count_replicate];omega

theorem alarm (a : Bool) (u v : Word) :
    detector.eventually (encoded a u v) ↔ drains (program a u v) := by
  rw [encoded,machine,Balance.Lever.exact,score,verdict]
  obtain ⟨p,q⟩ := counts u v
  rw [p,q]
  exact and_congr_right (fun _ => by omega)

theorem first (a : Bool) (u v : Word) (t : Nat) :
    firstAt (encoded a u v) t ↔ drains (program a u v) ∧ t=arrival (data u v) := by
  rw [←alarm,encoded,machine,Balance.Lever.reading,Balance.Lever.exact];rfl

theorem issued (a : Bool) (l r : Word) :
    tape (startWord a l r) 8=input l r++batch a := by
  have m := Slant.block (startWord a l r) 0 (control a) (input l r) rfl
  cases a <;> exact m

theorem displayed (a : Bool) (l r : Word) :
    let z := machine a l r
    let j := launch (r.length-1) (payload l r).length
    let t := landing (slots l r)
    let d := read (run z 1) (j+1) outputSites
    let w := startWord a l r
    read z j controlSites=control a ∧ d=batch a ∧
      tape w 8=input l r++d ∧
      read (run z t) (j+↑t) outputSites=d ∧
      tape w w.length=d++(words false l++words true r) := by
  dsimp only
  unfold machine
  have m := echo a (r.length-1) (payload l r) 1 rfl
  rw [show (1:Int)=↑(1:Nat) by rfl,m,echo _ _ _ _ (by unfold landing;omega),
    size,firstBatch]
  exact ⟨heads _ _ _,rfl,issued _ _ _,rfl,rfl⟩

theorem state (a : Bool) (l r : Word) :
    let w := startWord a l r
    config source w w.length=⟨⟨0,by decide⟩,(!a)::tail l r⟩ := by
  let w := startWord a l r
  have h : tape w w.length=(!a)::tail l r := by
    unfold w;rw [size,firstBatch];rfl
  have p := HiddenTile.Ivy.Fifo.phase (by rw [h];simp : tape w w.length≠[])
  have q : HiddenTile.Ivy.Fifo.cursor source w.length=⟨0,by decide⟩ := by
    apply Fin.ext
    change w.length%2=0
    unfold w;rw [size];omega
  rw [q] at p
  change (config source w w.length).tape=_ at h
  dsimp only
  change config source w w.length=_
  generalize config source w w.length=c at p h ⊢
  cases c with
  | mk s u => dsimp only at p h;rw [p,h]

theorem onward (a : Bool) (u v : Word) :
    Halts CTS.next CTS.halted (⟨⟨0,by decide⟩,(!a)::tail (lhs u) (rhs u v)⟩ : CTS.Config source) ↔
    drains (program a u v) := by
  have h := state a (lhs u) (rhs u v)
  let w := program a u v
  change config source w w.length=_ at h
  rw [←h]
  constructor
  · rintro ⟨i,p⟩
    refine ⟨w.length+i,?_⟩
    rw [Rotor.Front.Pair.Compass.Triad.iterateAdd]
    exact p
  rintro ⟨i,p⟩
  have hi : w.length≤i := by
    have t : tape w w.length≠[] := by
      change (config source w w.length).tape≠[]
      rw [h];simp
    exact Nat.le_of_not_lt fun l => Veil.earlier_live _ _ _ t _ l p
  refine ⟨i-w.length,?_⟩
  rw [config,←Rotor.Front.Pair.Compass.Triad.iterateAdd,Nat.add_sub_of_le hi]
  exact p

def edited (a : Bool) (u v : Word) (t : Nat) :=
  if t=0 then encoded a u v
  else run (change (encoded a u v) 1 (atWrite u v)) (t-1)

theorem exchange (a : Bool) (u v : Word) (t : Nat) (ht : 0<t) :
    edited a u v t=run (encoded (!a) u v) t := by
  rw [edited,if_neg (by omega),encoded,machine,atWrite,threshold,data,collapse,←run_add,
    Nat.add_sub_of_le ht];rfl

theorem initialQuiet (a : Bool) (u v : Word) :
    ¬detector.fires (encoded a u v) := by
  intro g
  have p : firstAt (encoded a u v) 0 := ⟨g,fun _ _ => Nat.zero_le _⟩
  have z := ((first _ _ _ _).mp p).2
  unfold Balance.arrival at z;omega

theorem editedAt (a : Bool) (u v : Word) (t : Nat) :
    detector.fires (edited a u v t) ↔ detector.fires (run (encoded (!a) u v) t) := by
  cases t
  case zero => exact iff_of_false (initialQuiet _ _ _) (initialQuiet _ _ _)
  rw [exchange _ _ _ _ (by omega)]

theorem editedAlarm (a : Bool) (u v : Word) :
    (∃t,detector.fires (edited a u v t)) ↔ drains (program (!a) u v) := by
  simp only [editedAt]
  exact alarm _ _ _

theorem coupled (a : Bool) (u v : Word) :
    let z := encoded a u v
    let w := program a u v
    let old := run z 1 (atWrite u v)
    let later := tail (lhs u) (rhs u v)
    old=(!a) ∧ config source w w.length=⟨⟨0,by decide⟩,old::later⟩ ∧
      config source (program (!a) u v) w.length=⟨⟨0,by decide⟩,(!old)::later⟩ ∧
      (detector.eventually z ↔ drains w) ∧
      ((∃t,detector.fires (edited a u v t)) ↔
        Halts CTS.next CTS.halted (⟨⟨0,by decide⟩,(!old)::later⟩ : CTS.Config source)) ∧
      (detector.eventually z ↔ a=false ∧ u.count true<v.count true) ∧
      ((∃t,detector.fires (edited a u v t)) ↔ a=true ∧ u.count true<v.count true) := by
  have h : run (encoded a u v) 1 (atWrite u v)=(!a) := by
    rw [encoded,machine,atWrite,pin,data,threshold,column _ _ _ _ (by decide)]
    cases a <;> rfl
  dsimp only
  rw [h]
  have e : (program a u v).length=(program (!a) u v).length := by rw [program,program,size,size]
  refine ⟨rfl,state _ _ _,?_,alarm _ _ _,?_,(alarm _ _ _).trans (verdict _ _ _),?_⟩
  · rw [e];exact state _ _ _
  · rw [editedAlarm,onward]
  rw [editedAlarm,verdict]
  simp

end Rule30.Penta.Slant.Lever
