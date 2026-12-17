import Rule30.GridDelayBroadcast

/-!
Before contact the same three sites count directly in binary every
34 ticks. This holds on both contact phases. The pulse arrives on
a genuine count. The following nine ticks recode that value and
increment it or hold it according to the generated control bit.
-/
namespace Rule30.Grid.DelayWord.Running
open Ruler (frame)
open HiddenTile (Strip)
open Reservoir (ref stem)
open Supply (time row)

def start (s : Bool) := if s then 11 else 19
def tick (s : Bool) (m : Nat) := start s+34*m
def count (m : Nat) := (4+m)%8

def raw (x : Row) := 4*(x (-7)).toNat+2*(x (-5)).toNat+(x (-4)).toNat
def unpack (z : Nat) := 4*(z.testBit 0).toNat+2*(z.testBit 2).toNat+(z.testBit 3).toNat
def rotated (z : Nat) :=
  4*(z.testBit 0).toNat+(2*(z.testBit 2).toNat+(z.testBit 3).toNat+3)%4
def recode (b : Nat) := if b%4=1 then b else (b+4)%8

theorem read {x : Row} {n z : Nat} (h : Strip x (-7) n z) (l : 4≤n) :
    raw x=unpack z ∧ Octet.read x=rotated z := by
  have u := h 0 (by omega)
  have v := h 2 (by omega)
  have w := h 3 (by omega)
  rw [show (-7:Int)+↑(0:Nat)= -7 by omega] at u
  rw [show (-7:Int)+↑(2:Nat)= -5 by omega] at v
  rw [show (-7:Int)+↑(3:Nat)= -4 by omega] at w
  rw [raw,Octet.read,u,v,w]
  exact ⟨rfl,rfl⟩

def state (t : Nat) := Receiver.state 7 98 t
theorem time_state (t : Nat) : Strip (frame (ref 1) t) (-7) 7 (state t) := by
  have e : Strip (ref 1) (-7) 7 98 := by
    have p : ∀ i : Fin 7,ref 1 (-7+↑i.val)=Nat.testBit 98 i.val := by decide +kernel
    exact fun i l => p ⟨i,l⟩
  induction t with
  | zero => rw [Ruler.origin];exact e
  | succ t ih =>
    have u := HiddenTile.Pace.join (j:=0) (l:=7) ih (Reservoir.pair_at 1 t)
      (Receiver.small (n:=7) (a:=98) (by decide) t)
    exact u.next.trim (by decide) rfl

theorem period : state 272=98 := by decide +kernel

theorem reduced (s : Bool) (m d : Nat) : state (tick s m+d)=state (tick s (m%8)+d) := by
  rw [state,state,Receiver.wrapped (p:=272) (by decide) (by decide) period,
    Receiver.wrapped (p:=272) (by decide) (by decide) period (tick s (m%8)+d),
    show (tick s m+d)%272=(tick s (m%8)+d)%272 by unfold tick;omega]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 3200000 in
theorem table : ∀ (s : Bool) (j : Fin 8),
    unpack (state (tick s j.val))=count j.val ∧
    rotated (state (tick s j.val+1))=recode (count j.val) := by decide +kernel

theorem clock (s : Bool) (m : Nat) :
    raw (frame (ref 1) (tick s m))=count m ∧
    Octet.read (frame (ref 1) (tick s m+1))=recode (count m) := by
  rw [(read (time_state (tick s m)) (by decide)).1,
    (read (time_state (tick s m+1)) (by decide)).2,reduced s m 1,
    show state (tick s m)=state (tick s (m%8)) from reduced s m 0,
    show count m=count (m%8) by unfold count;omega]
  exact table s ⟨m%8,by omega⟩

theorem actual (x u v : Word) (l : x.length=u.length) (k : Nat) (s : Bool)
    (m : Nat) (e : tick s m≤time x u v k) :
    raw (frame (row x u v k 1) (tick s m))=count m ∧
    Octet.read (frame (row x u v k 1) (tick s m+1))=recode (count m) := by
  have p := Supply.contact_wait (Supply.ready x u v l k 1)
    (Supply.original x u v k 1) _ e
  have q (i : Int) (h : i< -2) :
      frame (row x u v k 1) (tick s m+1) i=frame (ref 1) (tick s m+1) i := by
    rw [HiddenTile.advance,HiddenTile.advance,p _ (by omega),p _ (by omega),p _ (by omega)]
  rw [raw,Octet.read,p _ (by decide),p _ (by decide),p _ (by decide),
    q _ (by decide),q _ (by decide),q _ (by decide)]
  exact clock s m

def turns (x u v : Word) (k : Nat) :=
  20+Drift.seed v+(if Drift.direction v then 1+1109*k else 1111*k)+
    1104*Order.units x.length+Order.score0 x u

theorem arrives (x u v : Word) (k : Nat) :
    time x u v k=tick (Drift.direction v) (turns x u v k) := by
  unfold time tick start turns
  cases e : Drift.direction v
  · rw [(Drift.forward v e k).2,if_neg (by decide),if_neg (by decide)]
    omega
  rw [(Drift.backward v e k).2,if_pos rfl,if_pos rfl]
  omega

theorem result (x u v : Word) (l : x.length=u.length) (k : Nat) :
    let y := row x u v k 1
    let t := time x u v k
    let w := count (turns x u v k)
    raw (frame y t)=w ∧ Octet.read (frame y (t+1))=recode w ∧
      Octet.read (frame y (t+9))=(recode w+(Drift.direction v).toNat)%8 := by
  have b := actual x u v l k (Drift.direction v) (turns x u v k)
    (by rw [arrives];exact Nat.le_refl _)
  rw [←arrives] at b
  exact ⟨b.1,b.2,(Octet.step x u v l k).trans (by rw [Octet.before,b.2])⟩

end Rule30.Grid.DelayWord.Running
