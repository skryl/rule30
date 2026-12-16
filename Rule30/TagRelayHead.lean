import Rule30.TagRelayStockGate

/-! A 585-command lead, an 18-command crossing and a 189-command
return. All variants expose their bit on exactly the same column and
phase as Holly.Toggle. The middle can keep all three pending bits. -/
namespace Rule30.TagRelay.Head
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Recurrent (frame)
open Fir (view)

/-- Both crossing modes have the same time budget and sensor behavior. -/
structure Path where
  lead : Code
  gate : Row → Row
  back : Code
  src : Value → Phase
  dst : Value → Phase
  bit : Value → Bool
  next : Map
  leadCost : cost lead=585
  backCost : cost back=189
  route : ∀i, Holly.apply lead (entry (arrive (label i)))=src i
  showBit : ∀{x y i},Held x (gate y) (src i) → run x 141 (-58)=bit i
  cross : ∀{x y i},Held x (gate y) (src i) → Held (frame x 18) y (dst i)
  leave : ∀i,Holly.apply back (dst i)=entry (next i)

def Path.stage (p : Path) (y : Row) := load p.lead (p.gate (load p.back y))
def Path.last (p : Path) (y : Row) := batch land (p.stage y)
def Round (x : Row) (i : Value) (p : Path) (y : Row) :=
  Packet x (Launch (arm 5752 (p.last y))) i

variable {x y z : Row} {i j : Value} {p : Path} {k n t : Nat}

theorem Round.signal (g : Round x i p y) :
    Launched (start x) 5752 (label i) (p.last y) := by
  obtain ⟨a,b⟩ := launch (y:=arm 5752 (p.last y)) g
  exact ⟨by decide,a,b⟩

theorem Round.arrive (g : Round x i p y) :
    Packet (view (run x 59241) 4752) (p.stage y) (Home.arrive (label i)) := by
  have v : Packet (frame (port (start x) 5752) 7) (p.stage y) (Home.arrive (label i)) :=
    landed (y:=p.stage y) ⟨g.signal.receive.1,g.signal.receive.2⟩
  have e : frame (port (start x) 5752) 7=view (run x 59241) 4752 := by
    funext j
    rw [frame,port.actual,start,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rwa [e] at v

theorem Round.sent (g : Round x i p y) :
    Held (view (run x 66846) 1242) (p.gate (load p.back y)) (p.src i) := by
  have h := Held.step (a:=p.lead) (y:=p.gate (load p.back y)) g.arrive
  rw [p.leadCost,p.route] at h
  have e : frame (view (run x 59241) 4752) 585=view (run x 66846) 1242 := by
    funext j;rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [e] at h

theorem Round.observed (g : Round x i p y) : run x 66987 1184=p.bit i := by
  have h := p.showBit g.sent
  rw [Fir.view_run,←run_add,view] at h
  exact h

theorem Round.landed (g : Round x i p y) :
    Held (view (run x 67080) 1134) (load p.back y) (p.dst i) := by
  have h := p.cross g.sent
  have e : frame (view (run x 66846) 1242) 18=view (run x 67080) 1134 := by
    funext j;rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [e] at h

theorem recovery {a : Phase} (h : Held (view (run x 93) 1134) (load p.back y) a)
    (e : Holly.apply p.back a=entry i) : Packet (run x 2550) y i := by
  have q := Held.step (a:=p.back) (y:=y) h
  rw [p.backCost,e] at q
  have z : frame (view (run x 93) 1134) 189=run x 2550 := by
    funext j;rw [frame,Fir.view_run,←run_add,view]
    congr 1 <;> omega
  rwa [z] at q

theorem Round.returned (g : Round x i p y) : Packet (run x period) y (p.next i) := by
  rw [show period=66987+2550 by decide,run_add]
  apply recovery (p:=p) _ (p.leave i)
  rw [←run_add]
  exact g.landed

private theorem move {t u : Nat} {b : Int}
    (h : run (view (run x u) b) (t-u) (-850-b)=run (view (run z u) b) (t-u) (-850-b))
    (l : u≤t) : run x t sensor=run z t sensor := by
  rw [Fir.view_run,Fir.view_run,←run_add,←run_add,Nat.add_sub_of_le l,view,view,
    show b+(-850-b)= -850 by omega] at h
  exact h

theorem Round.same (g : Round x i p y) (h : Round z j p y) (l : t<period) (d : t≠1291) :
    run x t sensor=run z t sensor := by
  unfold period at l
  by_cases a : t<965
  · exact Serial.early (z:=arm 5752 (p.last y)) g h a
  by_cases c : t≤59241
  · exact move (u:=965) (b:= -790)
      (g.signal.same h.signal (t:=t-965) (by omega) (by omega)) (by omega)
  by_cases w : t≤66846
  · apply move (u:=59241) (b:=4752) _ (by omega)
    exact behind p.lead (y:=p.gate (load p.back y)) g.arrive h.arrive
      (by rw [p.leadCost];omega) (by rw [p.leadCost];decide)
  by_cases u : t≤67080
  · apply move (u:=66846) (b:=1242) _ (by omega)
    exact sameWest g.sent.base h.sent.base (by omega)
  apply move (u:=67080) (b:=1134) _ (by omega)
  exact behind p.back (y:=y) g.landed h.landed
    (by rw [p.backCost];omega) (by rw [p.backCost];decide)

def Path.expand (p : Path) : Stock.Extension :=
  ⟨p.next,p.last,fun g => Round.returned (p:=p) g,fun g h => Round.same (p:=p) g h⟩
def Path.card (p : Path) := Stock.Card.custom p.expand

theorem launch {s : Stock.Script} (g : Stock.Ready x s n 0 i) (l : k<n)
    (e : s k=p.card) :
    Round (Home.orbit x k) (Stock.value s i k) p (Stock.tape s n (k+1)) := by
  have h := (g.atTurn (Nat.le_of_lt l)).round l
  rw [e] at h
  exact h

theorem observed {s : Stock.Script} (g : Stock.Ready x s n 0 i) (l : k<n)
    (e : s k=p.card) : Stock.pin x k=p.bit (Stock.value s i k) := by
  rw [Stock.pin,run_add]
  exact (launch g l e).observed

end Rule30.TagRelay.Head
