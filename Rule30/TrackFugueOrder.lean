import Rule30.TrackFugueOrbit

/-! The physical coordinates of each active one in the Y tape.
The order of the contacts comes from the actual write and read
scripts. One record of that order corresponds to one X child. -/
namespace Rule30.TrackFugue
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1500000

def digit (b : Bool) (i : Nat) := (tile b)[i]?.getD false
def hotX (b : Bool) (i : Nat) := pin i (if digit b i then x1 i else x0 i)
structure Record where
  owner : Nat
  offset : Nat
  label : Bool
  deriving DecidableEq,Repr

def script (b : Bool) (i : Nat) : List Record :=
  if digit b i then [⟨i,3,true⟩,⟨i,10,false⟩,⟨i,19,true⟩] else [⟨i,2,false⟩]
def gather (b : Bool) :=
  (List.range 8).flatMap fun i => if i%2=1 then script b i else []
def record (b : Bool) (j : Nat) := (gather b)[j]?.getD ⟨0,0,false⟩
def contact (r : Record) := (Ysites r.owner)[r.offset]?.getD 0
def port (b : Bool) (j : Nat) := contact (record b j)
def rail (i : Nat) (v : Bool) := pin i (if v then x1 i else x0 i)

theorem order (b : Bool) :
    (gather b).length=8 ∧ (gather b).map Record.label=tile (!b) ∧
    (gather b).map Record.label=(Track.thin (tile b).tail).flatMap (Track.emit payload) ∧
    ((gather b).map contact).Nodup := by
  cases b <;> decide +kernel

theorem source (b : Bool) (i : Fin 8) :
    (script b i.val).map Record.label=Track.emit payload (digit b i.val) ∧
    ((script b i.val).map (fun r => some r.label))++[none]=table.write true (digit b i.val) ∧
    ((script b i.val).map Record.offset)=
      (List.range (Y (digit b i.val)).length).filter
        (fun j => (Y (digit b i.val))[j]?.getD false) := by
  cases b <;> decide +revert +kernel

theorem emitted (b : Bool) (j : Fin 8) :
    let r := record b j.val
    r.owner<8 ∧ r.owner%2=1 ∧ r∈script b r.owner ∧
    (gather b)[j.val]?=some r ∧ r.label=digit (!b) j.val ∧ port b j.val<1816 := by
  cases b <;> decide +revert +kernel

theorem sockets (b : Bool) (j : Fin 8) :
    hotX b j.val<1816 ∧ hotX b j.val∈Xsites j.val ∧
    ∀ v : Bool,rail j.val v<1816 ∧
      (Xsites j.val)[if v then 1 else 0]?=some (rail j.val v) := by
  cases b <;> decide +revert +kernel

end Rule30.TrackFugue
