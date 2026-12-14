import Rule30.WatchHeadDrive
import Rule30.WatchRayFaces
import Rule30.WatchRayHideCheck

/-!
The first fifty payload cells, including both registers and H, reset
to the same word. The next cell supplies a live operand on every
round. A rightward head reads it after 34 ticks.
-/
namespace Rule30.Watched.Control.Motion.Head.Hidden

open FeedRail Vault Vault.Ray
open Diagonal.Packets.Ground renaming right → ray

def side (b : Bool) : Face := if b then .high else .low
def shape (x : Nat) (b : Bool) := (side b).slot.pattern.has x
def literal (b : Bool) (z : Nat) := (side b).slot.pattern.bits+2^70*z
def word := 0x90fc80073757
def table (u v : Bool) : Duet.Map :=
  if u==v then fun _ => position u
  else if u then Duet.perm 2 3 0 1 else id

def gate (f : Gate) := table (f false) (f true)
def body (f : Gate) := unit 34 false [gate f] ++ hide

theorem hide_size : width hide=241 ∧ time hide=646 := by
  unfold hide
  have a : width (pulses 46 38482016704505)=0 ∧
      time (pulses 46 38482016704505)=46 := by decide +kernel
  rw [(plus _ _).1,(plus _ _).2,(plus _ _).1,(plus _ _).2,a.1,a.2,
      (turns_size 2).1,(turns_size 2).2,width,time,Op.width,Op.time,
      (turns_size 18).1,(turns_size 18).2]
  decide

theorem valid (b : Bool) (z : Nat) : shape (literal b z) b := by
  unfold shape literal Pattern.has
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd
      (Nat.pow_dvd_pow _ (by cases b <;> decide : (side b).slot.pattern.size≤70)) _),Nat.add_zero]
  cases b <;> decide

theorem stored {x : Nat} {b : Bool} (h : shape x b) :
    x%2^50=word ∧ x.testBit 50=b := by
  have k : 50<(side b).slot.pattern.size := by cases b <;> decide
  have u := Match.same h 50 k
  unfold shape Pattern.has at h
  rw [u,←Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow _ (Nat.le_of_lt k)),h]
  cases b <;> decide

theorem value {x : Nat} {b : Bool} (h : shape x b) : entry 34 false x=position b := by
  have e := (face (s:=side b) h).2
  change position (extra 34 false ^^ extract false (readout x 34))=_
  rw [e]
  cases b <;> rfl

theorem size (f : Gate) :
    width (body f)=338+Duet.travel [gate f] ∧ time (body f)=826+Duet.duration [gate f] := by
  have a := Ray.size 34 false [gate f]
  rw [body,(plus _ _).1,(plus _ _).2,a.1,a.2.1,hide_size.1,hide_size.2,
      show (extra 34 false).toNat=0 by decide, Bool.toNat_false]
  omega

theorem bounds (f : Gate) :
    34<width (body f) ∧ width (body f)≤34+34+time (body f) := by
  have a := (Duet.lengths [gate f]).2.1
  rw [(size f).1,(size f).2]
  omega

def block (f : Gate) :=
  Block.scan template 34 (body f) (Nat.le_of_lt (bounds f).1) (bounds f).2

theorem performance (f : Gate) :
    (block f).steps=860+Duet.duration [gate f] ∧
    (block f).span=304+Duet.travel [gate f] := by
  change 34+time (body f)=_ ∧ width (body f)-34=_
  rw [(size f).1,(size f).2]
  omega

theorem hide_ok {x : Nat} {b : Bool} (h : Duet.Holds x (position b)) :
    legal hide x=true ∧ shape (result hide x) b := by
  cases b
  · exact tucked h
  exact away h

private theorem combined {x : Nat} {u : Bool} {m : Program}
    (h : legal m x=true) (g : Duet.Holds (result m x) (position u)) :
    legal (m++hide) x=true ∧ shape (result (m++hide) x) u := by
  obtain ⟨l,k⟩ := hide_ok g
  obtain ⟨_,_,_,r,t⟩ := join m hide (fun _ => false) x
  rw [r,t,h,l]
  exact ⟨rfl,k⟩

theorem transformed (f : Gate) (b : Bool) :
    Duet.compute [gate f] (position b)=position (f b) := by
  cases b <;> unfold gate <;> cases f false <;> cases f true <;> rfl

theorem done {m : Program} {x : Nat} {b : Bool}
    (p : 34≤width (m++hide)) (l : width (m++hide)≤34+34+time (m++hide))
    (h : ∀ i<34,readout x i=readout template i)
    (a : legal m (walk x 34)=true)
    (g : Duet.Holds (result m (walk x 34)) (position b)) :
    let r := Block.scan template 34 (m++hide) p l
    r.good x ∧ shape (r.update x) b := by
  obtain ⟨k,t⟩ := combined a g
  exact ⟨⟨h,k⟩,t⟩

theorem action {x : Nat} {b : Bool} (h : shape x b) (f : Gate) :
    (block f).good x ∧ shape ((block f).update x) (f b) := by
  have u := (face (s:=side b) h).1
  obtain ⟨a,g⟩ := process 34 (walk x 34) false [gate f]
  have e : Ray.input 34 false (walk x 34)=position b := value h
  rw [e,transformed] at g
  unfold block body
  exact done _ _ u a g

def drive : Drive Gate where
  meaning := id
  shape := shape
  cell := 50
  literal := literal
  act := block
  valid := valid
  value h := (stored h).2
  pos f := by rw [(performance f).2];omega
  ok h := action h

end Rule30.Watched.Control.Motion.Head.Hidden
