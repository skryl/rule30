import Rule30.DoubleRelayBobbinTrackPostOrigin

/-! Reading the unknown instance and recovering the unshifted receiver's
column. Each sample at zero adds one bit of the missing past. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Scope.Origin
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Fir (view view_run)
open TrackUniform (pad pack)
open TrackOrigin (root tag)
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

def rewind (s : Nat → Bool) (n : Nat) := strip blank 0 s (n+1)
def extract (P : Word) (m : Nat) (x : Row) : Word :=
  List.ofFn fun i : Fin m => x (↑(entry m i.val)-164-↑(lag P m))
def prior (P : Word) (m : Nat) (x : Row) := trace x (-↑(lag P m))

variable {n : Nat} {s : Nat → Bool} (e : ∀i≤n,s i=trace (board h) 0 i)
include e

theorem western : ∀j : Int,-↑n≤j → rewind s n j=board h j := by
  have a : ∀j>(0:Int),board h j=blank j :=
    fun j l=>(front h).2 _ (by omega)
  have b := recovery (n:=n+1) a (s:=s) (fun i l=>e i (by omega))
  exact fun _ _=>b _ (by omega)

theorem supplied (l : lag P w.length+164≤n) : extract P w.length (rewind s n)=w := by
  unfold extract
  apply List.ext_getElem (List.length_ofFn)
  intro i _ f
  rw [List.getElem_ofFn,western h e _ (by omega),board,view,
    show (164:Int)+↑(lag P w.length)+(↑(entry w.length i)-164-↑(lag P w.length))=
      ↑(entry w.length i) by omega,input h i f]

theorem column (l : lag P w.length≤n) :
    Samples h (n-lag P w.length+1) (prior P w.length (rewind s n)) := by
  intro i m
  have f : run (rewind s n) i (-↑(lag P w.length))=run (board h) i (-↑(lag P w.length)) :=
    light_cone (fun _ _ _=>western h e _ (by omega))
  rw [prior,trace,f,board,view_run,view,
    show (164:Int)+↑(lag P w.length)+ -↑(lag P w.length)=164 by omega]
  rfl

/-- The decoded input is available after a linear number of samples
in the length of the literal header. -/
theorem identified (l : lag P w.length+164≤n) :
    let m := Odometer.first s n-164
    m=w.length ∧ extract P m (rewind s n)=w ∧
      Samples h (n-lag P m+1) (prior P m (rewind s n)) := by
  have g : w.length≤lag P w.length := Nat.le_add_left _ _
  have f : Odometer.first s n-164=w.length := by rw [count h e];omega
  dsimp only
  rw [f]
  exact ⟨rfl,supplied h e l,column h e (by omega)⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Scope.Origin
