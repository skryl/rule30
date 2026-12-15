import Rule30.HiddenTileSweepOutput

/-! Literal packets at all reached comparisons, including the
comparisons after earlier reports. The initial slots are independent
at fixed first length, threshold and continuation. -/
namespace Rule30.HiddenTile.Sweep
open Curtain (Query top time size port places dock slot)
open Restart (Bits)
open Balance (block)
open Siren (base)

variable {x y z : Row} {k m : Nat} {u v : Bits} {b : Bool}

theorem Ready.packet (a : Ready x k (u++b::v) m y) :
    Strip x (slot (u++b::v).length u.length) 8280 (block b) := by
  have p := places k u v b
  intro i hi
  rw [a.high.data _ (by omega) (by omega),show slot (u++b::v).length u.length+↑i+
    Curtain.shift (u++b::v).length=Balance.position k (u++b::v).length (u.length+1)+↑i by omega]
  exact Balance.packet k u v b i hi

theorem exposed {jobs : Bits → List Query} {w : Bits} {us rs : List Query}
    (atQ : jobs w=us++⟨u++b::v,k⟩::rs) :
    Strip (run ((code jobs).row w) (elapsed us (⟨u++b::v,k⟩::rs)))
      (slot (u++b::v).length u.length) 8280 (block b) := by
  have a := initial jobs w
  rw [atQ] at a
  exact (ready (arrived a)).packet

theorem replace (a : Ready x k (u++b::v) m y) (r : Ready z k (u++false::v) m y)
    (i : Int) (hi : i<top (size (u++b::v).length)) :
    let j := slot (u++b::v).length u.length
    x i=if j≤i ∧ i<j+8280 then (block b).testBit (i-j).toNat else z i := by
  dsimp only
  have e : (u++false::v).length=(u++b::v).length := by simp
  have p := places k u v b
  by_cases l : i<port k (u++b::v).length
  · rw [if_neg (by omega),a i hi,r i (by rw [e];exact hi),plant,plant,e,if_pos l,if_pos l]
  have f (w : Bits) : Curtain.Ready (Curtain.plant k w m y) k w m y := fun _ _ => rfl
  have w := Curtain.replace (u:=u) (b:=b) (v:=v) (f _) (f _) i hi
  dsimp only at w
  rw [a i hi,r i (by rw [e];exact hi),plant,plant,if_neg l,if_neg (show ¬i<port k (u++false::v).length by rw [e];exact l)]
  rw [Curtain.plant,Curtain.plant,if_neg l,if_neg (show ¬i<port k (u++false::v).length by rw [e];exact l)] at w
  exact w

theorem exterior (jobs : Bits → List Query) (w : Bits) (i : Int)
    (hi : Curtain.top (Siren.width (jobs w))≤i) :
    (code jobs).row w i=Station.code.right.read (i-Curtain.top (Siren.width (jobs w))).toNat := by
  have h := Siren.positive (jobs w)
  rw [Encoding.row]
  simp only [code,List.length_ofFn]
  split
  · rename_i b
    unfold base at b
    omega
  split
  · rename_i b
    unfold base at b
    omega
  apply congrArg Station.code.right.read
  unfold base
  omega

theorem independent (k : Nat) (rs : List Query) (u v : Bits) (b : Bool) (i : Int) :
    let j := Curtain.slot (u++b::v).length u.length
    let f := code (fun w => ⟨w,k⟩::rs)
    f.row (u++b::v) i=if j≤i ∧ i<j+8280 then (Balance.block b).testBit (i-j).toNat
      else f.row (u++false::v) i := by
  dsimp only
  have l : (u++b::v).length=(u++false::v).length := by simp
  let jobs := fun w : Bits => (⟨w,k⟩ : Query)::rs
  by_cases hi : i<Curtain.top (Siren.width (jobs (u++b::v)))
  · have e := ready (initial jobs (u++b::v))
    have f := ready (initial jobs (u++false::v))
    have d : duration (jobs (u++b::v))=duration (jobs (u++false::v)) := by
      unfold jobs
      rw [duration,duration,period,period,l]
    rw [d] at e
    exact replace e f i hi
  have a := Curtain.places k u v b
  have h := (Curtain.reach k (u++b::v)).2.2
  unfold Curtain.entry at h
  have z : ¬(Curtain.slot (u++b::v).length u.length≤i ∧
      i<Curtain.slot (u++b::v).length u.length+8280) := by
    change ¬i<Curtain.top (Curtain.size (u++b::v).length) at hi
    omega
  have t : Curtain.top (Siren.width (jobs (u++false::v)))=Curtain.top (Siren.width (jobs (u++b::v))) := by
    unfold jobs
    rw [Siren.width,Siren.width,l]
  rw [if_neg z,exterior jobs _ _ (by omega),exterior jobs _ _ (by omega),t]

end Rule30.HiddenTile.Sweep
