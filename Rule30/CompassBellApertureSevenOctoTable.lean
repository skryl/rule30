import Rule30.CompassBellApertureSevenOctoPulse

/-!
A truth table chooses the left rail. Its forty pulses are independent
of all three input wires. The eight possible prefixes on the right are
the same for every selection.
-/
namespace Rule30.Watched.Control.Seven.Edge.Octo

def word (s : State) : Nat :=
  [36257855,732479,33971573311,2446885655103,1188097413695,321964607,1059666186815,97964607][s.val]!

def span (s : State) : Nat := [26,23,36,42,41,31,40,28][s.val]!

def program (g : Gate) : Nat :=
  [0x917f2ff481, 0xfbf5aff481, 0xeba5aff481, 0xdfb5aff481, 0x17fbff5c81, 0xbf5ff5fc81, 0xfb5cbffc81, 0xe5fbf5f381,
   0x2fef97fb81, 0xb5fe2ffb81, 0xbefeff7b81, 0xebfe2ffb81, 0xf5beff5941, 0xfaff7df741, 0x6bfb5fed41, 0xf5dcbff141,
   0xf5ddff5c81, 0xb5febffc81, 0xfdfdebfc81, 0xbf5fcbfc81, 0xe9797f5c81, 0xdf2ff5fc81, 0x6bf97f7c81, 0x7af97f5c81,
   0xfe2ff77b81, 0xbeffb5ff81, 0x2f5ff77b81, 0xfb5df2ff81, 0xfceffdff81, 0xe77f8f8bc1, 0x2ff5ffd941, 0xbecba74bc1,
   0xfbef7ddc81, 0xb5ff5ddc81, 0xefbf7ddc81, 0xdf2ffddc81, 0xefbffbfc81, 0xed7ffbfc81, 0x6bebfeef81, 0x76fbfffc81,
   0xfb5fcbff81, 0xdfdfee5941, 0xebd7afff81, 0x7dea5fff81, 0x6bfeefbd41, 0x524effed41, 0xbeffdfed41, 0xdebfb2f941,
   0xe52ffff481, 0xe5fddff481, 0x2fefeeeec1, 0x48bffff481, 0xfdebff7c81, 0xafeffbfc81, 0xeb2ffdfc81, 0xdddff5fc81,
   0xfdfcbeff81, 0xb5ffbeff81, 0xebfbf88bc1, 0xd22e5fff81, 0xeefd7f65c1, 0x7f7b8be5c1, 0x488bffd941, 0x777ffe5941,
   0xcbfbf5dc81, 0xfdfddddc81, 0x6bfbf5dc81, 0x7daff5dc81, 0xfa4efffc81, 0x7aff97fc81, 0xebf7dfde81, 0xddfeffde81,
   0xe5fd2fff81, 0x175eb5ff81, 0xefd79777c1, 0x97f65fff81, 0xfb8baff481, 0x4bcbaff481, 0xfdf6bff481, 0xc5d6bff481,
   0xe5fdaffc81, 0xbeffeff681, 0xb5fefdcf81, 0xb5ffeff681, 0xddff7f7c81, 0x4bfd7ffc81, 0x7dff7f7c81, 0xf65fd7f681,
   0xbdddf7cf81, 0xf7ddf7cf81, 0x9dfdf7cf81, 0x4b765fff81, 0xfdafe5ff81, 0xf77777fb61, 0xaf45cbe5c1, 0x652ffffdc1,
   0xfbf5df5c81, 0xdf7ddf5c81, 0x7af5df5c81, 0x7f7ddf5c81, 0x977ddfde81, 0xafe97ffc81, 0xfae5ff5c81, 0x7a97ff5c81,
   0xaeeefffb81, 0x7afeff7b81, 0xfdfefffb81, 0x797f2ffb81, 0xb97fef5941, 0xdebfbe5941, 0xc5ff5fed41, 0xf7ffbff141,
   0xf7afe5fc81, 0x7dfdffdac1, 0xe3efff5c81, 0xafefb5fc81, 0x97f2ff5c81, 0xf7cbff7c81, 0xfdaff5fc81, 0x7765ff5c81,
   0xefb97f7b81, 0x7cbd777b81, 0x7de97f7b81, 0xd97d777b81, 0xdfdfe5ff81, 0x97f7dff481, 0x775df36bc1, 0xf7fd7ff481,
   0xfa97dff481, 0xefd7fff481, 0xf7f7dff481, 0xde8bffb941, 0xbd7d777b81, 0xfdaff77b81, 0xfcbd777b81, 0x797d7f7b81,
   0xf5eeff5c81, 0x7daff5fc81, 0x97cbff7c81, 0xf7f2ff5c81, 0x2fefb5fc81, 0x63efff5c81, 0xfdfdffdac1, 0xa45ffdcf81,
   0xf5f3bff141, 0xddff5fed41, 0xbfbd7fed41, 0xbb297f77c1, 0xf5ebd7fb81, 0xefb2ff7b81, 0xfafeff7b81, 0x7debebff81,
   0xfa97ff5c81, 0x7ae5ff5c81, 0xfbe97ffc81, 0x177ddfde81, 0xff7ddf5c81, 0xfaf5df5c81, 0xdebfdf5c81, 0xebfddf5c81,
   0xe52ffffdc1, 0xaefbe74bc1, 0xbdf7ee97c1, 0x7dafe5ff81, 0xdf7f7eff81, 0xfdfdf7cf81, 0x77ddf7cf81, 0x7f7df7cf81,
   0xdaff7dfc81, 0xb5ff7f7c81, 0xcbfd7ffc81, 0xdddf7f7c81, 0xf7dfd7f681, 0xebffbbb941, 0x6bfd7ff681, 0xf7fdaffc81,
   0xefa5aff481, 0x7df6bff481, 0xcbcbaff481, 0x75bb5ff481, 0xee765fff81, 0xbbd4bfff81, 0x975eb5ff81, 0xc5ca5fff81,
   0x4bfeffde81, 0x6bf7dfde81, 0xfaff97fc81, 0x7a4efffc81, 0xefbef5dc81, 0xebfbf5dc81, 0xdf7af5dc81, 0x7f2ff5dc81,
   0xf77ffe5941, 0xc88bffd941, 0xfdaff9d941, 0xded7fdff81, 0xf22e5fff81, 0x6bfbf88bc1, 0xbb5fbeff81, 0xdebfeeff81,
   0xbefbe5fc81, 0xdfaffdfc81, 0xfb2ffbfc81, 0x77f7ff7c81, 0xb5fddff481, 0xafefeeeec1, 0xfb5ffff481, 0x652ffff481,
   0xbf597ff141, 0xb5ffb577c1, 0xd24effed41, 0xebfeefbd41, 0xbbd7afff81, 0xfb52ffff81, 0xaf5fee5941, 0x75d2ffff81,
   0xf6fbfffc81, 0xbf45fff681, 0xdaff5ffc81, 0xbeeefff681, 0xb5fdfddc81, 0x5c8bfdf681, 0x7dff5ddc81, 0xebfdfddc81,
   0xefbd7fd941, 0xeba5ffd941, 0x7daffb6bc1, 0x7ceffdff81, 0xdf7fdfff81, 0xaf5ff77b81, 0xdaffb5ff81, 0x7aeff77b81,
   0xb9797f5c81, 0xebf97f7c81, 0xf6bff5fc81, 0x7f797f5c81, 0x97fdebfc81, 0xf4bfd7fc81, 0xdebffbfc81, 0x77dffbfc81,
   0xb5eeff5941, 0xebfb5fed41, 0x7aff7df741, 0x75beff5941, 0xefef77fb81, 0x6bfeff7b81, 0x7bbf2ffb81, 0xafef97fb81,
   0xbee9dffc81, 0xfaff5ff681, 0x7aff5ffc81, 0x97fbff5c81, 0xeaf5aff481, 0xfea5aff481, 0xaff5aff481, 0xf17f2ff481][g.val]!

def eval (g : Gate) (s : State) := g.val.testBit s.val

def pulses (g : Gate) := (List.range 40).map (fun i => (program g).testBit i)

def passes (g : Gate) (s : State) :=
  trace (eval g s) (pulses g) (span s) (word s)

set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

private theorem slot0 (g : Gate) : passes g 0=true := by decide +revert +kernel
private theorem slot1 (g : Gate) : passes g 1=true := by decide +revert +kernel
private theorem slot2 (g : Gate) : passes g 2=true := by decide +revert +kernel
private theorem slot3 (g : Gate) : passes g 3=true := by decide +revert +kernel
private theorem slot4 (g : Gate) : passes g 4=true := by decide +revert +kernel
private theorem slot5 (g : Gate) : passes g 5=true := by decide +revert +kernel
private theorem slot6 (g : Gate) : passes g 6=true := by decide +revert +kernel
private theorem slot7 (g : Gate) : passes g 7=true := by decide +revert +kernel

theorem checked (g : Gate) (s : State) : passes g s=true := by
  have h : ∀ i : State,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by decide +kernel
  rcases h s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slot0 g
  · exact slot1 g
  · exact slot2 g
  · exact slot3 g
  · exact slot4 g
  · exact slot5 g
  · exact slot6 g
  · exact slot7 g

end Rule30.Watched.Control.Seven.Edge.Octo
