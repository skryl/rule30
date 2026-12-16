import Rule30.TrackChimeSpindleLayout

namespace Rule30.TrackChime.Spindle
open Rule30.DoubleRelay.Bobbin.Track
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000

/-! The literal header and input themselves constitute the transport,
including the direction bit. No independent copy is installed. -/

def front : Word := [true,false,false,false,true]
def trailer := Rotor.Front.Pair.Compass.Queue.data (Latch.table P) ++ [true]

theorem literalBit (m : Nat) (b : Bool) (i : Nat) :
    east m b i=((front ++ (word m b ++ trailer))[i]?).getD false := by
  have a := header m b
  rw [List.append_assoc (word _ _)] at a
  rw [east,TrackUniform.row,Encoding.row,front,trailer,←a]
  simp only [show (TrackOrigin.literal (Latch.table P)).start _=0 by rfl,
    if_neg (show ¬(↑i:Int)<0 by omega),Int.sub_zero,show (↑i:Int).toNat=i by rfl]
  split
  · rename_i h
    simp [List.getElem?_eq_getElem h]
  rename_i h
  rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
  exact (show ∀k,(TrackOrigin.literal (Latch.table P)).right.read k=false from fun k =>
    by simp [TrackOrigin.literal,Watched.code,Period.read]) _

theorem below (m : Nat) (b : Bool) (j : Int) (l : j<604) :
    install m b j=Steer.base j := by
  rw [install]
  split
  · rfl
  rw [show j-599=↑(j-599).toNat by omega,literalBit,
    List.getElem?_append_left (by change _<5;omega)]
  have a : ∀i : Fin 5,(front[i.val]?).getD false=Steer.base (599+↑i.val) :=
    by decide +kernel
  exact (a ⟨(j-599).toNat,by omega⟩).trans (by congr 1;dsimp;omega)

theorem atInput (m : Nat) (b : Bool) (i : Nat) :
    install m b (604+↑i)=((word m b ++ trailer)[i]?).getD false := by
  rw [install,if_neg (by omega),show (604:Int)+↑i-599=↑(5+i:Nat) by omega,literalBit,
    List.getElem?_append_right (show front.length≤5+i by change 5≤_;omega),
    show 5+i-front.length=i by change 5+i-5=i;omega]

theorem cell (m : Nat) (b : Bool) (i : Nat) (l : i<scale m*55) :
    install m b (604+↑i)=data m b i := by
  rw [atInput,List.getElem?_append_left (by rw [size];exact l),digit m b i l]
  rfl

theorem panel (m : Nat) (b : Bool) (j : Int) (l : j<↑(marker m)) :
    install m b j=Steer.base j := by
  by_cases p : j<604
  · exact below _ _ _ p
  have v := large m
  rw [show j=604+↑(j-604).toNat by omega,cell _ _ _ (by unfold marker at l;omega),
    data,if_pos (by omega)]

theorem signal (m : Nat) (b : Bool) (k : Nat) (l : k<32) :
    install m b (↑(marker m)+↑k)=pulse b k := by
  have t := large m
  have a : 604≤marker m := by unfold marker;omega
  rw [show (↑(marker m):Int)+↑k=604+↑(marker m+k-604:Nat) by omega,
    cell _ _ _ (by unfold marker;omega),data,if_neg (by omega),if_pos (by omega),
    show 604+(marker m+k-604)-marker m=k by omega]

theorem present (m : Nat) (b : Bool) :
    Steer.Present (install m b) (marker m) b := by
  constructor
  · intro j l
    have := alignment m
    rw [panel _ _ _ l,Steer.wall,Steer.base,Steer.base]
    congr 2;omega
  intro k l
  have u : k<32 := by cases b <;> exact Nat.lt_of_lt_of_le l (by decide)
  rw [signal _ _ _ u]
  exact (by decide +kernel : ∀a,∀r : Fin (Steer.width a),
    (Steer.body a).testBit r.val=pulse a r.val) b ⟨k,l⟩

theorem only (m : Nat) (j : Int) :
    install m false j≠install m true j ↔ j=↑(marker m)+1 := by
  have s := large m
  have p : 604≤marker m := by unfold marker;omega
  by_cases h : j<604
  · rw [below _ _ _ h,below _ _ _ h]
    simp;omega
  rw [show j=604+↑(j-604).toNat by omega]
  by_cases l : (j-604).toNat<scale m*55
  · rw [cell _ _ _ l,cell _ _ _ l,data,data]
    unfold pulse
    split
    · simp;omega
    split
    · split <;> simp <;> omega
    simp;omega
  rw [atInput,atInput,List.getElem?_append_right (by rw [size];omega),
    List.getElem?_append_right (by rw [size];omega),size,size]
  simp
  unfold marker
  omega

end Rule30.TrackChime.Spindle
