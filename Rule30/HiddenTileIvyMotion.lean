import Rule30.HiddenTileIvyInstall

/-! A two-bit packet can move east over any distance. The
same number of ticks returns all four possible values and
recovers exactly the same specified western continuation. -/
namespace Rule30.HiddenTile.Ivy
open Two.Feedback
open Two.Feedback.Control
open Two.Feedback.Five (Held State)
open Willow (Slot encode unpack static route)
open Recurrent (frame)
open Fir (view)

def labels (i : Slot) : State := [0,3,4,2][i.val]!
def inverse (s : State) : Slot := [0,0,3,1,2][s.val]!
def cmds := [340051,265886]
def plans (i : Slot) : Dense.Steps :=
  [([(19,"33331"),(8,"33313")]),([(16,"33331"),(8,"33331")]),
    ([(18,"33313"),(8,"33331")]),([(20,"33331"),(8,"33331")])][i.val]!
def choose (s : State) := Twig.first (order (unpack s))
def returnTo (m : Twig.Map) (s : State) := encode (m (inverse s))

def lift (y : Row) := Twig.entry.load (Twig.warm 0 800 (view y 800))
def source (n : Nat) (m : Twig.Map) (y : Row) := arm n (Dense.load cmds (static (returnTo m) y))
def loader (n : Nat) (m : Twig.Map) (y : Row) := static choose (lift (source n m y))
def releaseAt (x : Row) := view (run x 943) (-866)
def receiveAt (x : Row) (n : Nat) := frame (port (releaseAt x) n) 2
def Flight (x : Row) (n : Nat) (i : Slot) (m : Twig.Map) (y : Row) :=
  24≤n ∧ Held x (loader n m y) (encode i)

variable {x y : Row} {m : Twig.Map} {i : Slot} {n : Nat}

theorem cmds.safe : cmds.all Dense.safe=true := by decide +kernel

theorem recognized (i : Slot) : Five.check (labels i) cmds (plans i) 18 (release i)=true := by
  decide +revert +kernel

theorem labels.invert (i : Slot) : inverse (labels i)=i := by decide +revert

theorem primer (x : Row) :
    releaseAt x=view (run (frame (frame x 10) 1) 800) (-800) := by
  have h : frame (frame x 10) 1=view (run x 143) (-66) := by
    funext t
    rw [frame,Twig.ten,Fir.view_run,←run_add,view,view]
    congr 1;omega
  funext t
  rw [releaseAt,h,Fir.view_run,←run_add,view,view,view]
  congr 1;omega

theorem Flight.launch (h : Flight x n i m y) :
    Launched (releaseAt x) n i (Dense.load cmds (static (returnTo m) y)) := by
  have q := route (f:=choose) (y:=lift (source n m y)) h.2
  rw [choose,Willow.unpack.encode] at q
  obtain ⟨a,b⟩ := Twig.entered (y:=Twig.warm 0 800 (view (source n m y) 800)) q
  obtain ⟨u,z⟩ := Twig.lift a b
  rw [show (0:Int)-↑(800:Nat)= -800 by decide] at u z
  rw [←show 10*80=800 by decide,←Twig.after] at z
  rw [primer]
  refine ⟨h.1,?_,?_⟩
  · intro j l
    rw [view,u _ (by omega),view,show (800:Int)+(-800+j)=j by omega]
    rfl
  intro k l
  rw [view,Int.zero_add]
  exact Strip.trim z (warm i).1 (warm i).2 k l

theorem Flight.pass (h : Flight x n i m y) : Held (receiveAt x n) (static (returnTo m) y) (labels i) := by
  have q := Five.run_all cmds.safe h.launch.receive.1 h.launch.receive.2 (recognized i)
  rw [show cmds.length=2 by decide] at q
  exact q

theorem Flight.moved (h : Flight x n i m y) :
    Held (view (run x (1446+10*n)) (↑n-1023)) y (encode (m i)) := by
  have q := route (f:=returnTo m) (y:=y) h.pass
  rw [returnTo,labels.invert] at q
  have a : frame (receiveAt x n) 10=view (run x (1446+10*n)) (↑n-1023) := by
    have b : ∀z,frame z 2=view (run z 26) (-12) := by
      intro z;funext k
      rw [frame,view]
      congr 1;omega
    funext k
    rw [Twig.ten,receiveAt,b,port.actual,releaseAt,Fir.view_run,←run_add,Fir.view_run,←run_add,
      Fir.view_run,←run_add]
    simp only [view]
    congr 1 <;> omega
  rwa [a] at q

end Rule30.HiddenTile.Ivy
