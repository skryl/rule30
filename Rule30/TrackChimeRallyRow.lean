import Rule30.TrackChimeRallyTiles

namespace Rule30.TrackChime.Rally
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)

/-! A fixed literal start, one fixed eight-rule program,
and a common precomputed suffix for each size. -/

def east (s : List Slot) (m : Nat) := TrackUniform.row U (input s m)
def install (s : List Slot) (m : Nat) : Row := fun i =>
  if i<15 then Steer.base i else east s m (i-15)
def trailer := Rotor.Front.Pair.Compass.Queue.data (Latch.table U) ++ [true]

variable (s : List Slot) (m : Nat)

theorem safe (h : fits s m) (e : signal s=false) : Safe (false,input s m) := by
  apply back (k:=2)
  · change 2<(input s m).length
    rw [input,List.length_append,length];omega
  rw [launch,←show base s=sel (strip s) by rw [base,absent _ e]]
  exact stable _ _ h

theorem collapse (h : fits s m) (e : countCalls s=1) :
    ((Latch.machine U).state (false,input s m) (2+(2*m+3))).2.length=1 := by
  rw [Machine.advance,launch]
  apply short
  rw [activated s m h,e]
  have := side _ _ h
  omega

theorem source (h : fits s m) (l : legal s) :
    Latch.Emitter U (input s m) (signal s=true) := by
  apply Latch.Edge.of_unit
  · intro u
    have q := size_input s m
    rw [u,List.length_nil] at q
    omega
  constructor
  · rintro ⟨i,e⟩
    cases t : signal s
    · exact False.elim (safe s m h t i e)
    rfl
  intro f
  refine ⟨_,collapse s m h ?_⟩
  rw [legal] at l
  rw [l,f];rfl

theorem pad (h : fits s m) : TrackUniform.pad (input s m)=5 := by
  rw [TrackUniform.pad,size_input]
  have := padded _ _ h
  omega

theorem header (h : fits s m) :
    (TrackOrigin.literal (Latch.table U)).data (TrackUniform.pack (input s m))=
      lead ++ (input s m ++ trailer) := by
  rw [TrackUniform.layout,TrackUniform.pack,pad _ _ h]
  simp only [lead,trailer,show List.replicate 5 false=[false,false,false,false,false] by rfl,
    List.append_assoc,List.cons_append,List.nil_append]

theorem literal (h : fits s m) (i : Nat) :
    east s m i=((lead ++ (input s m ++ trailer))[i]?).getD false := by
  rw [east,TrackUniform.row,Encoding.row,←header _ _ h]
  simp only [show (TrackOrigin.literal (Latch.table U)).start _=0 by rfl,
    if_neg (show ¬(↑i:Int)<0 by omega),Int.sub_zero,show (↑i:Int).toNat=i by rfl]
  split
  · rename_i h
    simp [List.getElem?_eq_getElem h]
  rename_i h
  rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
  exact (show ∀k,(TrackOrigin.literal (Latch.table U)).right.read k=false from fun k =>
    by simp [TrackOrigin.literal,Watched.code,Period.read]) _

theorem west (h : fits s m) (i : Int) (l : i<23) :
    install s m i=Steer.base i := by
  rw [install]
  split
  · rfl
  rw [show i-15=↑(i-15).toNat by omega,literal _ _ h,
    List.getElem?_append_left (show (i-15).toNat<lead.length by change _<8;omega)]
  have t : ∀a : Fin 8,(lead[a.val]?).getD false=Steer.base (15+↑a.val) := by decide +kernel
  rw [t ⟨(i-15).toNat,by omega⟩]
  congr 1;dsimp;omega

theorem expose (h : fits s m) (i : Nat) (l : i<(strip s).length) :
    install s m (23+↑i)=((strip s)[i]?).getD false := by
  rw [install,if_neg (by omega),show (23:Int)+↑i-15=↑(8+i:Nat) by omega,
    literal _ _ h,List.getElem?_append_right (show lead.length≤8+i by change 8≤_;omega),
    show 8+i-lead.length=i by change 8+i-8=i;omega,
    List.getElem?_append_left (by rw [input,List.length_append];omega),input,
    List.getElem?_append_left l]

def mount : Crank.Mount U (input s m) where
  x := install s m
  d := 15
  n := 0
  lower := fun i l => if_pos (by omega)
  upper := fun i l => if_neg (by omega)

end Rule30.TrackChime.Rally
