import Rule30.HiddenTileRailWest

/-! A fixed pair of periodic tails, a finite program of linear
extent and one independent carry-in cell. After the calculation
every sample of the moving memory reads the same result. -/
namespace Rule30.HiddenTile.Rail
open Buffer (Command Digits wire encode applyAll duration)
open Restart (Bits)

def machine (f : Bits → List Command) : Encoding where
  left := west
  right := ⟨[false],by decide⟩
  start w := base (amount (pad (f w.tail)))
  data w :=
    let rs := pad (f w.tail)
    let y := base (amount rs)
    List.ofFn fun i : Fin (port rs+57-y).toNat =>
      launch rs (w.head?.getD false) (y+↑i.val)

theorem row (f : Bits → List Command) (v : Bits) (b : Bool) :
    (machine f).row (b::v)=launch (pad (f v)) b := by
  let rs := pad (f v)
  funext i
  rw [Encoding.row]
  dsimp only [machine,List.tail_cons,List.head?_cons,Option.getD_some]
  split
  · rename_i l
    exact (past (finish rs b).free (aligned (f v)) i l).symm
  rename_i l
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show base (amount (pad (f v)))+↑(i-base (amount (pad (f v)))).toNat=i by omega]
  rename_i q
  simp only [List.length_ofFn] at q
  rw [silent _ _ _ (by omega)]
  simp [Period.read]

theorem toggle (f : Bits → List Command) (v : Bits) (i : Int) :
    (machine f).row (false::v) i≠(machine f).row (true::v) i ↔
      i=port (pad (f v))+22 := by
  rw [row,row,single]

def time (k : Nat) := 48+duration (k+padding k)+68

theorem shape (rs : List Command) : time rs.length=amount (pad rs)+68 := by
  rw [time,amount,pad,List.length_append,List.length_replicate]

theorem stored (f : Bits → List Command) (v : Bits) (b : Bool) :
    State (run ((machine f).row (b::v)) (time (f v).length)) (-10) (!(applyAll b (f v))) := by
  rw [row,shape,run_add]
  have h := finish (pad (f v)) b
  rw [passes] at h
  exact capture h.free h.1

theorem result (f : Bits → List Command) (v : Bits) (b : Bool) (m : Nat) :
    run ((machine f).row (b::v)) (time (f v).length+68*m) (1-10*↑m)=(!(applyAll b (f v))) := by
  rw [run_add]
  exact (stored f v b).read m

theorem persists (f : Bits → List Command) (v : Bits) (b : Bool) (n m : Nat) :
    let x := run ((machine f).row (b::v)) (time (f v).length+68*n)
    run (Register.set x (1-10*↑n) true) (68*m) (1-10*↑(n+m))=true := by
  dsimp only
  rw [run_add,show (1:Int)-10*↑n= -10-10*↑n+11 by omega,
    show (1:Int)-10*↑(n+m)= -10-10*↑n+11-10*↑m by omega]
  exact ((stored f v b).repeat n).permanent m

theorem formula (ds : Digits) (b : Bool) (m : Nat) :
    run ((machine (encode Buffer.raw)).row (b::wire ds))
      (time ds.length+68*m) (1-10*↑m)=(!(Buffer.formula b ds)) := by
  have h := result (encode Buffer.raw) (wire ds) b m
  rwa [Buffer.encoded,List.length_map,Buffer.evaluation] at h

theorem sum (ds : Digits) (b : Bool) (m : Nat) :
    run ((machine (encode Buffer.add)).row (b::wire ds))
      (time ds.length+68*m) (1-10*↑m)=false ↔
      2^ds.length≤Buffer.first ds+Buffer.second ds+b.toNat := by
  have h := result (encode Buffer.add) (wire ds) b m
  rw [Buffer.encoded,List.length_map] at h
  rw [h,←Buffer.overflow]
  simp

theorem order (ds : Digits) (b : Bool) (m : Nat) :
    run ((machine (encode Buffer.order)).row (b::wire ds))
      (time ds.length+68*m) (1-10*↑m)=false ↔
      Buffer.second ds<Buffer.first ds+b.toNat := by
  have h := result (encode Buffer.order) (wire ds) b m
  rw [Buffer.encoded,List.length_map] at h
  rw [h,←Buffer.greater]
  simp

end Rule30.HiddenTile.Rail
