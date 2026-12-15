import Rule30.HiddenTileSpruceTail

/-! One stationary detector is exactly the raw complete comparison
band of the second generated launch. Every earlier and later tick
is silent. Each of the four separate contact edits erases the hit. -/
namespace Rule30.HiddenTile.Spruce
open Rotor.Front.Pair.Compass.Queue
open Ruler (frame)
open Fir (view)
open Watched.Control.Motion.Vault.Ray (walk)
open Plate (tag)

theorem relative (i : Nat) (l : i<19) :
    reader.row 51 (14+↑i)=tag.testBit i := by
  have e : ((walk header 102)>>>14)%2^19=tag := by decide +kernel
  rw [←e,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,Nat.testBit_shiftRight]
  change frame (Mast.row header) 102 (14+↑i)=_
  rw [show (14:Int)+↑i=0+↑(14+i:Nat) by omega,top.run]

theorem literal (y : Row) :
    detector.fires y ↔ reader.parse (view y (-1080)) 3 [true]=true := by
  have a := (reader.parsed (n:=51) (j:=3) (u:=[true]) rfl 3 [true]).mpr ⟨rfl,rfl⟩
  rw [fires]
  rw [Fast.Clock.parse,Fast.Clock.check,reader.band,
    show Fast.precision 3 [true]=9 from rfl,tap9] at a ⊢
  constructor
  · intro p i l u
    change i≤32 at u
    rw [←a i l u,show i=(14:Int)+↑(i-14).toNat by omega,relative _ (by omega),
      view,show (-1080:Int)+(14+↑(i-14).toNat)= -1066+↑(i-14).toNat by omega,p _ (by omega)]
  intro p i l
  have g := (p (14+↑i) (by omega) (by change (14:Int)+↑i≤32;omega)).trans
    (a _ (by omega) (by change (14:Int)+↑i≤32;omega)).symm
  rw [relative _ l,view,show (-1080:Int)+(14+↑i)= -1066+↑i by omega] at g
  exact g

theorem band (x : Row) :
    detector.fires (run x 6255) ↔ reader.parse (frame (second x) 98) 3 [true]=true := by
  have e : frame (second x) 98=view (run x 6255) (-1080) := by
    funext i
    rw [frame,second,Fir.view_run,←run_add,view,view,
      show (-1178:Int)+(i+↑(98:Nat))= -1080+i by omega]
  rw [e,literal]

theorem alarm (b : Bool) (t : Nat) :
    detector.fires (run (load b) t) ↔ b=true ∧ t=6255 := by
  by_cases l : t<9800
  · have h := checkedPrefix (r:= -2200) (j:=0) (d:=9800) (by decide) (Plate.ordinary b) l
    rwa [edit,if_pos l] at h
  have z := (launched b).clear (by omega : 3456≤t-6157)
  rw [←run_add,show 6157+(t-6157)=t by omega] at z
  exact iff_of_false z (by omega)

theorem veto (t : Nat) :
    ¬detector.fires (edit (load true) 6 72 t) ∧
    ¬detector.fires (edit (load true) 790 849 t) ∧
    ¬detector.fires (edit (load true) 6157 (-1149) t) ∧
    ¬detector.fires (edit (load true) 6255 (-1056) t) :=
  ⟨shut (j:=12066) initialEdits.1 (by decide) (by decide) (by decide) Plate.edit1 t,
    shut (j:=12059) initialEdits.2 (by decide) (by decide) (by decide) Plate.edit2 t,
    shut (j:=4694) lateEdits.1 (by decide) (by decide) (by decide) Plate.edit3 t,
    shut (j:=4689) lateEdits.2 (by decide) (by decide) (by decide) Plate.edit4 t⟩

theorem event (b : Bool) : detector.eventually (load b) ↔ b=true := by
  constructor
  · rintro ⟨t,g⟩
    exact ((alarm b t).mp g).1
  intro e
  exact ⟨6255,(alarm b _).mpr ⟨e,rfl⟩⟩

theorem detects (b : Bool) :
    detector.eventually (load b) ↔
      Halts CTS.next Mast.target.marked (CTS.initial Mast.program [false,b]) := by
  rw [event,←encoded,(installed b).copied.decides,source]

theorem detectsSecond (b : Bool) :
    detector.eventually (load b) ↔
      Halts CTS.next target.marked (CTS.initial program [b]) := by
  rw [event,source]

end Rule30.HiddenTile.Spruce
