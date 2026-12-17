import Rule30.TrackLyricWestProbePacked

/-! An explicit 35-bit injection for all cell states, including
unreachable combinations of reset flags and stale history. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1500

structure Bits (α : Type) (n : Nat) where
  put : α → List Bool
  size : ∀x,(put x).length=n
  same : ∀x y,put x=put y → x=y

variable {α β : Type} {m n : Nat}

def Bits.link (a : Bits α m) (b : Bits β n) : Bits (α × β) (m+n) where
  put s := a.put s.1 ++ b.put s.2
  size s := by simp [a.size,b.size]
  same x y e := by
    obtain ⟨p,q⟩ := List.append_inj e ((a.size _).trans (a.size _).symm)
    exact Prod.ext (a.same _ _ p) (b.same _ _ q)

def Bits.via (b : Bits β n) (g : α → β) (f : β → α) (e : ∀x,f (g x)=x) :
    Bits α n where
  put x := b.put (g x)
  size _ := b.size _
  same x y p := calc
    x = f (g x) := (e x).symm
    _ = f (g y) := congrArg f (b.same _ _ p)
    _ = y := e y

def bit : Bits Bool 1 := ⟨fun x => [x],fun _ => rfl,by simp⟩
def duo : Bits Pair 2 := bit.link bit
def tri : Bits Older 3 := bit.link duo
def packetBits : Bits Packet 4 :=
  (bit.link tri).via
    (fun | none => (false,false,blank) | some d => (true,d.last,d.pair))
    (fun s => if s.1 then some ⟨s.2.2,s.2.1⟩ else none)
    (by intro x;cases x <;> rfl)
def colorBits : Bits Color 2 :=
  duo.via (fun n => (decide (n=1),decide (n=2)))
    (fun p => if p.1 then 1 else if p.2 then 2 else 0)
    (by decide)
def wireBits : Bits (Wire → Bool) 3 :=
  tri.via (fun g => (g .done,g .anchor,g .occupied))
    (fun x w => match w with | .done => x.1 | .anchor => x.2.1 | .occupied => x.2.2)
    (by intro g;funext w;cases w <;> rfl)
def motorBits : Bits Motor 5 :=
  (bit.link (duo.link colorBits)).via (fun s => (s.mirror,s.wave,s.color))
    (fun x => ⟨x.1,x.2.1,x.2.2⟩) (fun _ => rfl)
def cellBits : Bits Cell 23 :=
  (packetBits.link ((duo.link wireBits).link
    ((motorBits.link motorBits).link (colorBits.link colorBits)))).via
    (fun s => (s.msg,(s.pilot,s.echo),(s.first,s.second),s.a,s.b))
    (fun x => ⟨x.1,x.2.1.1,x.2.1.2,x.2.2.1.1,x.2.2.1.2,x.2.2.2.1,x.2.2.2.2⟩)
    (fun _ => rfl)
def recentBits : Bits Recent 8 := packetBits.link (duo.link duo)
def alphabet : Bits Block 35 :=
  (bit.link (cellBits.link (recentBits.link tri))).via
    (fun b => (b.hot,b.now,b.recent,b.older))
    (fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩) (fun _ => rfl)

theorem width (b : Block) : (alphabet.put b).length=35 := alphabet.size _
theorem faithful (a b : Block) : alphabet.put a=alphabet.put b ↔ a=b :=
  ⟨alphabet.same _ _,congrArg _⟩

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
